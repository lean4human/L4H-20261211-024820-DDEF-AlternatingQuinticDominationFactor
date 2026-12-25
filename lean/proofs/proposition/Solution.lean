import Target

open Polynomial

private def adjMaskDDEF : Fin 10 → ℕ
  | 0 => 535
  | 1 => 843
  | 2 => 717
  | 3 => 430
  | 4 => 689
  | 5 => 632
  | 6 => 486
  | 7 => 220
  | 8 => 330
  | 9 => 567

private def adjRelDDEF (v w : Fin 10) : Bool :=
  (v != w) && (adjMaskDDEF v).testBit w.1

private lemma adjRelDDEF_symm : ∀ v w : Fin 10, adjRelDDEF v w = true → adjRelDDEF w v = true := by
  decide

private lemma adjRelDDEF_loopless : ∀ v : Fin 10, adjRelDDEF v v = false := by
  decide

private lemma adjMaskDDEF_testBit (v w : Fin 10) :
    (adjMaskDDEF w).testBit v.1 = decide (v = w ∨ adjRelDDEF v w = true) := by
  revert v w
  decide

private lemma adjMaskDDEF_lt (w : Fin 10) : adjMaskDDEF w < 2 ^ 10 := by
  revert w
  decide

private def graphDDEF : SimpleGraph (Fin 10) where
  Adj v w := adjRelDDEF v w = true
  symm := ⟨fun _ _ h => adjRelDDEF_symm _ _ h⟩
  loopless := ⟨fun v hv => by simp [adjRelDDEF_loopless v] at hv⟩

private lemma graphDDEF_connected : graphDDEF.Connected := by
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ w : Fin 10, graphDDEF.Reachable 0 w := by
    intro w
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (show adjRelDDEF 0 1 = true by decide)
    · exact SimpleGraph.Adj.reachable (show adjRelDDEF 0 2 = true by decide)
    · exact (SimpleGraph.Adj.reachable (show adjRelDDEF 0 1 = true by decide)).trans
        (SimpleGraph.Adj.reachable (show adjRelDDEF 1 3 = true by decide))
    · exact SimpleGraph.Adj.reachable (show adjRelDDEF 0 4 = true by decide)
    · exact (SimpleGraph.Adj.reachable (show adjRelDDEF 0 4 = true by decide)).trans
        (SimpleGraph.Adj.reachable (show adjRelDDEF 4 5 = true by decide))
    · exact (SimpleGraph.Adj.reachable (show adjRelDDEF 0 1 = true by decide)).trans
        (SimpleGraph.Adj.reachable (show adjRelDDEF 1 6 = true by decide))
    · exact (SimpleGraph.Adj.reachable (show adjRelDDEF 0 2 = true by decide)).trans
        (SimpleGraph.Adj.reachable (show adjRelDDEF 2 7 = true by decide))
    · exact (SimpleGraph.Adj.reachable (show adjRelDDEF 0 1 = true by decide)).trans
        (SimpleGraph.Adj.reachable (show adjRelDDEF 1 8 = true by decide))
    · exact SimpleGraph.Adj.reachable (show adjRelDDEF 0 9 = true by decide)
  exact (h0 u).symm.trans (h0 v)

private def covMask (S : Finset (Fin 10)) : ℕ :=
  letI : Std.Commutative (fun a b : ℕ => a ||| b) := ⟨Nat.lor_comm⟩
  letI : Std.Associative (fun a b : ℕ => a ||| b) := ⟨Nat.lor_assoc⟩
  S.fold (· ||| ·) 0 adjMaskDDEF

private lemma covMask_empty : covMask ∅ = 0 := by
  simp [covMask]

private lemma covMask_insert {a : Fin 10} {s : Finset (Fin 10)} (ha : a ∉ s) :
    covMask (insert a s) = adjMaskDDEF a ||| covMask s := by
  let _ : Std.Commutative (fun x y : ℕ => x ||| y) := ⟨Nat.lor_comm⟩
  let _ : Std.Associative (fun x y : ℕ => x ||| y) := ⟨Nat.lor_assoc⟩
  exact Finset.fold_insert ha

private lemma covMask_lt (S : Finset (Fin 10)) : covMask S < 2 ^ 10 := by
  induction S using Finset.induction_on with
  | empty => simp [covMask_empty]
  | insert a s ha ih =>
    rw [covMask_insert ha]
    exact Nat.or_lt_two_pow (adjMaskDDEF_lt a) ih

private lemma testBit_covMask (S : Finset (Fin 10)) (v : Fin 10) :
    (covMask S).testBit v.1 = true ↔ (v ∈ S ∨ ∃ w ∈ S, graphDDEF.Adj v w) := by
  induction S using Finset.induction_on with
  | empty => simp [covMask_empty]
  | insert a s ha ih =>
    rw [covMask_insert ha, Nat.testBit_or, Bool.or_eq_true, adjMaskDDEF_testBit,
      decide_eq_true_eq, ih]
    constructor
    · rintro ((rfl | h) | (h | ⟨w, hw, hadj⟩))
      · exact Or.inl (Finset.mem_insert_self _ _)
      · exact Or.inr ⟨a, Finset.mem_insert_self _ _, h⟩
      · exact Or.inl (Finset.mem_insert_of_mem h)
      · exact Or.inr ⟨w, Finset.mem_insert_of_mem hw, hadj⟩
    · rintro (h | ⟨w, hw, hadj⟩)
      · rcases Finset.mem_insert.mp h with rfl | h
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inl h)
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Or.inl (Or.inr hadj)
        · exact Or.inr (Or.inr ⟨w, hw, hadj⟩)

private lemma testBit_1023 (k : ℕ) (hk : k < 10) : (1023 : ℕ).testBit k = true := by
  revert k hk
  decide

private lemma covMask_eq_full_iff (S : Finset (Fin 10)) :
    covMask S = 1023 ↔ ∀ v : Fin 10, v ∈ S ∨ ∃ w ∈ S, graphDDEF.Adj v w := by
  constructor
  · intro h v
    rw [← testBit_covMask, h]
    exact testBit_1023 v.1 v.2
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 10
    · rw [(testBit_covMask S ⟨k, hk⟩).mpr (h ⟨k, hk⟩), testBit_1023 k hk]
    · have hpow : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hk)
      have h1 : (covMask S).testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (covMask_lt S) hpow)
      have h2 : (1023 : ℕ).testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 1023 < 2 ^ 10) hpow)
      rw [h1, h2]

private def adjMaskNat (n : ℕ) : ℕ :=
  if h : n < 10 then adjMaskDDEF ⟨n, h⟩ else 0

private def countDomAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, cov, sz, target => if cov == 1023 && sz == target then 1 else 0
  | n + 1, cov, sz, target =>
    countDomAux n cov sz target +
    countDomAux n (cov ||| adjMaskNat n) (sz + 1) target

private lemma countDomAux_eq (n : ℕ) (hn : n ≤ 10) (cov sz target : ℕ) :
    countDomAux n cov sz target =
      ((Finset.univ.filter fun i : Fin 10 => i.1 < n).powerset.filter
        fun S => (cov ||| covMask S) = 1023 ∧ sz + S.card = target).card := by
  classical
  induction n generalizing cov sz with
  | zero =>
    have hempty : (Finset.univ.filter fun i : Fin 10 => i.1 < 0) = ∅ := by
      ext i; simp
    rw [hempty, Finset.powerset_empty, Finset.filter_singleton]
    simp only [countDomAux, covMask_empty, Nat.or_zero, Finset.card_empty, add_zero]
    by_cases h : cov = 1023 ∧ sz = target
    · rcases h with ⟨rfl, rfl⟩
      simp
    · have hbool : ((cov == 1023) && (sz == target)) = false := by
        cases h1 : (cov == 1023) <;> cases h2 : (sz == target) <;> simp_all
      rw [hbool]
      simp [h]
  | succ n ih =>
    have hnlt : n < 10 := hn
    have hset : (Finset.univ.filter fun i : Fin 10 => i.1 < n + 1) =
        insert ⟨n, hnlt⟩ (Finset.univ.filter fun i : Fin 10 => i.1 < n) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨n, hnlt⟩ : Fin 10) ∉ Finset.univ.filter fun i : Fin 10 => i.1 < n := by
      simp
    rw [hset, Finset.powerset_insert, Finset.filter_union]
    have hdisj : Disjoint
        ((Finset.univ.filter fun i : Fin 10 => i.1 < n).powerset.filter
          fun S => (cov ||| covMask S) = 1023 ∧ sz + S.card = target)
        (((Finset.univ.filter fun i : Fin 10 => i.1 < n).powerset.image (insert ⟨n, hnlt⟩)).filter
          fun S => (cov ||| covMask S) = 1023 ∧ sz + S.card = target) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image] at hS1 hS2
      rcases hS2.1 with ⟨T, _, rfl⟩
      exact hnotmem (hS1.1 (Finset.mem_insert_self _ _))
    rw [Finset.card_union_of_disjoint hdisj]
    simp only [countDomAux, adjMaskNat, hnlt, ↓reduceDIte]
    rw [ih (Nat.le_of_succ_le hn) cov sz, ih (Nat.le_of_succ_le hn) (cov ||| adjMaskDDEF ⟨n, hnlt⟩) (sz + 1)]
    congr 1
    rw [Finset.filter_image, Finset.card_image_of_injOn]
    · refine congrArg Finset.card (Finset.filter_congr fun S hS => ?_)
      have hSnot : (⟨n, hnlt⟩ : Fin 10) ∉ S := fun h => hnotmem (Finset.mem_powerset.mp hS h)
      rw [covMask_insert hSnot, Finset.card_insert_of_notMem hSnot, ← Nat.or_assoc]
      omega
    · intro S hS T hT hST
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS hT
      have hSnot : (⟨n, hnlt⟩ : Fin 10) ∉ S := fun h => hnotmem (hS.1 h)
      have hTnot : (⟨n, hnlt⟩ : Fin 10) ∉ T := fun h => hnotmem (hT.1 h)
      have := congrArg (fun X => X.erase ⟨n, hnlt⟩) hST
      simpa [Finset.erase_insert hSnot, Finset.erase_insert hTnot] using this

private lemma domCount_vals :
    List.map (fun k => countDomAux 10 0 0 k) (List.range 11) =
      [0, 0, 0, 56, 172, 242, 209, 120, 45, 10, 1] := by
  decide

private noncomputable def pZ : Polynomial ℤ :=
  X ^ 5 + 6 * X ^ 4 + 17 * X ^ 3 + 28 * X ^ 2 + 29 * X + 14

private noncomputable def pQ : Polynomial ℚ :=
  X ^ 5 + 6 * X ^ 4 + 17 * X ^ 3 + 28 * X ^ 2 + 29 * X + 14

private lemma pQ_eq_map_pZ : pQ = pZ.map (Int.castRingHom ℚ) := by
  simp [pQ, pZ]

private lemma pQ_monic : pQ.Monic := by
  unfold pQ
  monicity!

private lemma pQ_natDegree : pQ.natDegree = 5 := by
  unfold pQ
  compute_degree!

private lemma pZ_monic : pZ.Monic := by
  unfold pZ
  monicity!

private lemma domPoly_eq :
    (by
      classical
      exact Finset.sum
        ((Finset.univ : Finset (Fin 10)).powerset.filter
          (fun S => ∀ v : Fin 10, v ∈ S ∨ ∃ w ∈ S, graphDDEF.Adj v w))
        (fun S => (Polynomial.X : Polynomial ℚ) ^ S.card)) =
      X ^ 3 * (X + 2) ^ 2 * pQ := by
  classical
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Fin 10)).powerset.filter
      (fun S => ∀ v : Fin 10, v ∈ S ∨ ∃ w ∈ S, graphDDEF.Adj v w), S.card ∈ Finset.range 11 := by
    intro S _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (le_trans (Finset.card_le_univ S) (by simp))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ k ∈ Finset.range 11,
      (∑ S ∈ ((Finset.univ : Finset (Fin 10)).powerset.filter
          (fun S => ∀ v : Fin 10, v ∈ S ∨ ∃ w ∈ S, graphDDEF.Adj v w)).filter (fun S => S.card = k),
        (X : Polynomial ℚ) ^ S.card) =
      (countDomAux 10 0 0 k : Polynomial ℚ) * X ^ k := by
    intro k _
    have hsum : (∑ S ∈ ((Finset.univ : Finset (Fin 10)).powerset.filter
          (fun S => ∀ v : Fin 10, v ∈ S ∨ ∃ w ∈ S, graphDDEF.Adj v w)).filter (fun S => S.card = k),
        (X : Polynomial ℚ) ^ S.card) =
      (((Finset.univ : Finset (Fin 10)).powerset.filter
          (fun S => ∀ v : Fin 10, v ∈ S ∨ ∃ w ∈ S, graphDDEF.Adj v w)).filter (fun S => S.card = k)).card • (X : Polynomial ℚ) ^ k := by
      rw [← Finset.sum_const]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [(Finset.mem_filter.mp hS).2]
    rw [hsum, nsmul_eq_mul]
    congr 2
    rw [countDomAux_eq 10 (le_refl 10) 0 0 k]
    have huniv : (Finset.univ.filter fun i : Fin 10 => i.1 < 10) = Finset.univ := by
      ext i; simp
    rw [huniv, Finset.filter_filter]
    refine congrArg Finset.card (Finset.filter_congr fun S _ => ?_)
    simp [covMask_eq_full_iff]
  rw [Finset.sum_congr rfl hfiber]
  have hv := domCount_vals
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, List.cons.injEq, and_true] at hv
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  unfold pQ
  push_cast
  ring


private noncomputable def pF3 : Polynomial (ZMod 3) :=
  pZ.map (Int.castRingHom (ZMod 3))

private lemma pF3_eq : pF3 = X ^ 5 + 2 * X ^ 3 + X ^ 2 + 2 * X + 2 := by
  have h : pF3 = X ^ 5 + 6 * X ^ 4 + 17 * X ^ 3 + 28 * X ^ 2 + 29 * X + 14 := by
    simp [pF3, pZ]
  rw [h]
  have h6 : (6 : (ZMod 3)[X]) = 0 := by rw [← C_ofNat]; simp [show (6 : ZMod 3) = 0 by decide]
  have h17 : (17 : (ZMod 3)[X]) = 2 := by rw [← C_ofNat, ← C_ofNat]; congr 1
  have h28 : (28 : (ZMod 3)[X]) = 1 := by rw [← C_ofNat, ← C_1]; congr 1
  have h29 : (29 : (ZMod 3)[X]) = 2 := by rw [← C_ofNat, ← C_ofNat]; congr 1
  have h14 : (14 : (ZMod 3)[X]) = 2 := by rw [← C_ofNat, ← C_ofNat]; congr 1
  rw [h6, h17, h28, h29, h14]
  ring

private lemma pF3_natDegree : pF3.natDegree = 5 := by
  rw [pF3_eq]
  compute_degree!

private lemma pF3_no_root (a : ZMod 3) : pF3.eval a ≠ 0 := by
  rw [pF3_eq]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  fin_cases a <;> decide

private lemma pF3_no_quad_dvd (b c : ZMod 3) : ¬ ((X ^ 2 + C b * X + C c) ∣ pF3) := by
  intro ⟨q, hq⟩
  have hdeg : (X ^ 2 + C b * X + C c : Polynomial (ZMod 3)).natDegree = 2 := by
    compute_degree!
  have hmon : (X ^ 2 + C b * X + C c : Polynomial (ZMod 3)).Monic := by
    monicity!
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq
    have := pF3_natDegree; rw [hq] at this; simp at this
  have hqdeg : q.natDegree = 3 := by
    have h1 := congrArg natDegree hq
    rw [pF3_natDegree, hmon.natDegree_mul' hq0, hdeg] at h1
    omega
  have hqmon : q.Monic := by
    have hpm : pF3.Monic := by rw [pF3_eq]; monicity!
    rw [hq] at hpm
    exact hmon.of_mul_monic_left hpm
  have hq3 : q.coeff 3 = 1 :=
    calc q.coeff 3 = q.coeff q.natDegree := by rw [hqdeg]
      _ = 1 := hqmon.leadingCoeff
  have hqform : q = X ^ 3 + C (q.coeff 2) * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
    ext n
    by_cases hn : n ≤ 3
    · interval_cases n
      · simp [coeff_X_pow, coeff_C]
      · simp [coeff_X_pow]
      · simp [coeff_X_pow]
      · rw [hq3]; simp [coeff_X_pow]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      have hne3 : n ≠ 3 := by omega
      have hne2 : n ≠ 2 := by omega
      have hne1 : 1 ≠ n := by omega
      have hne0 : n ≠ 0 := by omega
      simp [coeff_X_pow, coeff_X, coeff_C, hne3, hne2, hne1, hne0]
  generalize hq2 : q.coeff 2 = q2
  generalize hq1 : q.coeff 1 = q1
  generalize hq0' : q.coeff 0 = q0
  rw [hq2, hq1, hq0'] at hqform
  have hexp : (X ^ 2 + C b * X + C c) * (X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0) =
      X ^ 5 + C (b + q2) * X ^ 4 + C (c + b * q2 + q1) * X ^ 3 +
      C (c * q2 + b * q1 + q0) * X ^ 2 + C (c * q1 + b * q0) * X + C (c * q0) := by
    simp only [map_add, map_mul]
    ring
  rw [hqform, hexp, pF3_eq] at hq
  have hpF3c : X ^ 5 + 2 * X ^ 3 + X ^ 2 + 2 * X + 2 =
      X ^ 5 + C (0 : ZMod 3) * X ^ 4 + C (2 : ZMod 3) * X ^ 3 + C (1 : ZMod 3) * X ^ 2 +
      C (2 : ZMod 3) * X + C (2 : ZMod 3) := by
    simp only [map_zero, map_one, map_ofNat]; ring
  rw [hpF3c] at hq
  have hc0 : (2 : ZMod 3) = c * q0 := by
    have := congrArg (fun f => f.coeff 0) hq
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
    simpa using this
  have hc1 : (2 : ZMod 3) = c * q1 + b * q0 := by
    have := congrArg (fun f => f.coeff 1) hq
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
    simpa using this
  have hc2 : (1 : ZMod 3) = c * q2 + b * q1 + q0 := by
    have := congrArg (fun f => f.coeff 2) hq
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
    simpa using this
  have hc3 : (2 : ZMod 3) = c + b * q2 + q1 := by
    have := congrArg (fun f => f.coeff 3) hq
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
    simpa using this
  have hc4 : (0 : ZMod 3) = b + q2 := by
    have := congrArg (fun f => f.coeff 4) hq
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
    simpa using this
  clear hq hdeg hmon hq0 hqdeg hqmon hq3 hqform hexp hpF3c hq2 hq1 hq0' q
  revert b c q2 q1 q0 hc0 hc1 hc2 hc3 hc4
  decide

private lemma monic_quad_form {K : Type*} [Field K] (g : Polynomial K)
    (hgdeg : g.natDegree = 2) (hgmon : g.Monic) :
    g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
  have hg2 : g.coeff 2 = 1 :=
    calc g.coeff 2 = g.coeff g.natDegree := by rw [hgdeg]
      _ = 1 := hgmon.leadingCoeff
  ext n
  by_cases hn : n ≤ 2
  · interval_cases n
    · simp [coeff_X_pow, coeff_C]
    · simp [coeff_X_pow]
    · rw [hg2]; simp [coeff_X_pow]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    have hne2 : n ≠ 2 := by omega
    have hne1 : 1 ≠ n := by omega
    have hne0 : n ≠ 0 := by omega
    simp [coeff_X_pow, coeff_X, coeff_C, hne2, hne1, hne0]

private lemma pF3_irreducible : Irreducible pF3 := by
  have hdeg : pF3.natDegree = 5 := pF3_natDegree
  have hne0 : pF3 ≠ 0 := by intro h; rw [h] at hdeg; simp at hdeg
  have hnu : ¬ IsUnit pF3 := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnu, fun a b hab => ?_⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hne0)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hne0)
  have hsum : a.natDegree + b.natDegree = 5 := by
    rw [← natDegree_mul ha0 hb0, ← hab, hdeg]
  by_contra h
  push Not at h
  have ha_pos : 0 < a.natDegree := by
    by_contra h0
    have h0' : a.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    exact h.1 (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree ha0, h0']; rfl))
  have hb_pos : 0 < b.natDegree := by
    by_contra h0
    have h0' : b.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    exact h.2 (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hb0, h0']; rfl))
  have hmin : a.natDegree = 1 ∨ b.natDegree = 1 ∨ a.natDegree = 2 ∨ b.natDegree = 2 := by omega
  rcases hmin with h1 | h1 | h2 | h2
  · have hdvd : a ∣ pF3 := ⟨b, hab⟩
    rcases Polynomial.exists_root_of_degree_eq_one (by rw [degree_eq_natDegree ha0, h1]; rfl) with ⟨r, hr⟩
    exact pF3_no_root r (eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hr)
  · have hdvd : b ∣ pF3 := ⟨a, by rw [mul_comm, hab]⟩
    rcases Polynomial.exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hb0, h1]; rfl) with ⟨r, hr⟩
    exact pF3_no_root r (eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hr)
  · have hdvd : C a.leadingCoeff⁻¹ * a ∣ pF3 := by
      refine ⟨C a.leadingCoeff * b, ?_⟩
      calc pF3 = a * b := hab
        _ = (C (a.leadingCoeff⁻¹ * a.leadingCoeff) * a) * b := by
            rw [inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr ha0), C_1, one_mul]
        _ = (C a.leadingCoeff⁻¹ * a) * (C a.leadingCoeff * b) := by
            rw [C_mul]; ring
    set g := C a.leadingCoeff⁻¹ * a
    have hgdeg : g.natDegree = 2 := by
      rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr ha0)), h2]
    have hgmon : g.Monic := by
      simpa [g, mul_comm] using monic_mul_leadingCoeff_inv ha0
    rw [monic_quad_form g hgdeg hgmon] at hdvd
    exact pF3_no_quad_dvd (g.coeff 1) (g.coeff 0) hdvd
  · have hdvd : C b.leadingCoeff⁻¹ * b ∣ pF3 := by
      refine ⟨C b.leadingCoeff * a, ?_⟩
      calc pF3 = b * a := by rw [mul_comm, hab]
        _ = (C (b.leadingCoeff⁻¹ * b.leadingCoeff) * b) * a := by
            rw [inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hb0), C_1, one_mul]
        _ = (C b.leadingCoeff⁻¹ * b) * (C b.leadingCoeff * a) := by
            rw [C_mul]; ring
    set g := C b.leadingCoeff⁻¹ * b
    have hgdeg : g.natDegree = 2 := by
      rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hb0)), h2]
    have hgmon : g.Monic := by
      simpa [g, mul_comm] using monic_mul_leadingCoeff_inv hb0
    rw [monic_quad_form g hgdeg hgmon] at hdvd
    exact pF3_no_quad_dvd (g.coeff 1) (g.coeff 0) hdvd

private lemma pQ_irreducible : Irreducible pQ := by
  have hirrZ : Irreducible pZ :=
    pZ_monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) pZ pF3_irreducible
  rw [pQ_eq_map_pZ]
  exact (pZ_monic.irreducible_iff_irreducible_map_fraction_map).mp hirrZ

private noncomputable def dpQ : Polynomial ℚ :=
  5 * X ^ 4 + 24 * X ^ 3 + 51 * X ^ 2 + 56 * X + 29

private lemma pQ_derivative_eq : pQ.derivative = dpQ := by
  unfold pQ dpQ
  simp only [derivative_add, derivative_mul, derivative_pow, derivative_X, derivative_ofNat,
    C_eq_natCast]
  norm_num
  ring

private noncomputable def qQ : Polynomial ℚ :=
  X ^ 5 + 35 * X ^ 4 + 668 * X ^ 3 + 5320 * X ^ 2 - 144400

private lemma qQ_monic : qQ.Monic := by
  unfold qQ
  monicity!

private lemma qQ_natDegree : qQ.natDegree = 5 := by
  unfold qQ
  compute_degree!


private lemma aeval_pQ_eq {K : Type*} [Field K] [Algebra ℚ K] (x : K) :
    aeval x pQ = x ^ 5 + 6 * x ^ 4 + 17 * x ^ 3 + 28 * x ^ 2 + 29 * x + 14 := by
  simp [pQ, map_ofNat]

private lemma eval₂_pZ_eq_aeval_pQ {K : Type*} [Field K] [Algebra ℚ K] (x : K) :
    Polynomial.eval₂ (algebraMap ℤ K) x pZ = aeval x pQ := by
  rw [pQ_eq_map_pZ, aeval_def, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

private lemma qQ_comp_dpQ_eq (x : pQ.SplittingField) (hx : aeval x pQ = 0) :
    aeval (aeval x pQ.derivative) qQ = 0 := by
  rw [pQ_derivative_eq]
  have h1 : x ^ 5 + 6 * x ^ 4 + 17 * x ^ 3 + 28 * x ^ 2 + 29 * x + 14 = 0 := by
    rw [← aeval_pQ_eq x, hx]
  have h2 : aeval (aeval x dpQ) qQ =
      (x ^ 5 + 6 * x ^ 4 + 17 * x ^ 3 + 28 * x ^ 2 + 29 * x + 14) *
      (3125 * x ^ 15 + 56250 * x ^ 14 + 488750 * x ^ 13 + 2714750 * x ^ 12 +
       10787275 * x ^ 11 + 32540624 * x ^ 10 + 77182761 * x ^ 9 + 147029996 * x ^ 8 +
       227616135 * x ^ 7 + 287578924 * x ^ 6 + 295655409 * x ^ 5 + 244534392 * x ^ 4 +
       158953598 * x ^ 3 + 77653450 * x ^ 2 + 26030487 * x + 4706254) := by
    simp only [qQ, dpQ, map_sub, map_add, map_mul, map_pow, map_ofNat, aeval_X]
    ring
  rw [h2, h1, zero_mul]

private lemma dpQ_inj_on_roots (x y : pQ.SplittingField)
    (hx : aeval x pQ = 0) (hy : aeval y pQ = 0)
    (hxy : aeval x pQ.derivative = aeval y pQ.derivative) : x = y := by
  rw [pQ_derivative_eq] at hxy
  have hrec : ∀ z : pQ.SplittingField, aeval z pQ = 0 →
      150034640 * z =
      -15131 * (aeval z dpQ) ^ 4 - 298925 * (aeval z dpQ) ^ 3 -
      4735068 * (aeval z dpQ) ^ 2 - 5570420 * (aeval z dpQ) - 57810160 := by
    intro z hz
    have hz1 : z ^ 5 + 6 * z ^ 4 + 17 * z ^ 3 + 28 * z ^ 2 + 29 * z + 14 = 0 := by
      rw [← aeval_pQ_eq z, hz]
    have hid : -15131 * (aeval z dpQ) ^ 4 - 298925 * (aeval z dpQ) ^ 3 -
        4735068 * (aeval z dpQ) ^ 2 - 5570420 * (aeval z dpQ) - 57810160 - 150034640 * z =
        (z ^ 5 + 6 * z ^ 4 + 17 * z ^ 3 + 28 * z ^ 2 + 29 * z + 14) *
        (-9456875 * z ^ 11 - 124830750 * z ^ 10 - 783407525 * z ^ 9 - 3075829680 * z ^ 8 -
         8407925611 * z ^ 7 - 16864159050 * z ^ 6 - 25480126305 * z ^ 5 - 29236853374 * z ^ 4 -
         25278403135 * z ^ 3 - 15942169240 * z ^ 2 - 6768974049 * z - 1585278226) := by
      simp only [dpQ, map_add, map_mul, map_pow, map_ofNat, aeval_X]
      ring
    rw [hz1, zero_mul] at hid
    linear_combination -hid
  have hmul : (150034640 : pQ.SplittingField) * x = (150034640 : pQ.SplittingField) * y := by
    rw [hrec x hx, hrec y hy, hxy]
  have hne : (150034640 : pQ.SplittingField) ≠ 0 := by norm_num
  exact mul_left_cancel₀ hne hmul

private lemma monic_eq_prod_X_sub_C {K : Type*} [Field K] (f : Polynomial K) (r : Fin 5 → K)
    (hfmon : f.Monic) (hfdeg : f.natDegree = 5) (hrinj : Function.Injective r)
    (hroots : ∀ i : Fin 5, f.eval (r i) = 0) :
    f = ∏ i : Fin 5, (X - C (r i)) := by
  have hdvd : (∏ i : Fin 5, (X - C (r i))) ∣ f := by
    refine Finset.prod_dvd_of_coprime ?_ fun i _ => Polynomial.dvd_iff_isRoot.mpr (hroots i)
    intro i _ j _ hij
    exact Polynomial.pairwise_coprime_X_sub_C hrinj hij
  rcases hdvd with ⟨c, hc⟩
  have hpmon : (∏ i : Fin 5, (X - C (r i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (r i)
  have hpdeg : (∏ i : Fin 5, (X - C (r i))).natDegree = 5 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (r i)]
    simp
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hc
    rw [hc] at hfdeg; simp at hfdeg
  have hcdeg : c.natDegree = 0 := by
    have h1 := congrArg natDegree hc
    rw [hfdeg, hpmon.natDegree_mul' hc0, hpdeg] at h1
    omega
  have hcmon : c.Monic := hpmon.of_mul_monic_left (hc ▸ hfmon)
  have hc1 : c = 1 := Polynomial.eq_one_of_monic_natDegree_zero hcmon hcdeg
  rw [hc, hc1, mul_one]

private lemma prod_erase_eq_vandermonde_sq {K : Type*} [CommRing K] (r : Fin 5 → K) :
    (∏ i : Fin 5, ∏ j ∈ Finset.univ.erase i, (r i - r j)) =
      (Matrix.det (Matrix.vandermonde r)) ^ 2 := by
  rw [Matrix.det_vandermonde]
  have he0 : (Finset.univ.erase (0 : Fin 5)) = {1, 2, 3, 4} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 5)) = {0, 2, 3, 4} := by decide
  have he2 : (Finset.univ.erase (2 : Fin 5)) = {0, 1, 3, 4} := by decide
  have he3 : (Finset.univ.erase (3 : Fin 5)) = {0, 1, 2, 4} := by decide
  have he4 : (Finset.univ.erase (4 : Fin 5)) = {0, 1, 2, 3} := by decide
  have hi0 : (Finset.Ioi (0 : Fin 5)) = {1, 2, 3, 4} := by decide
  have hi1 : (Finset.Ioi (1 : Fin 5)) = {2, 3, 4} := by decide
  have hi2 : (Finset.Ioi (2 : Fin 5)) = {3, 4} := by decide
  have hi3 : (Finset.Ioi (3 : Fin 5)) = {4} := by decide
  have hi4 : (Finset.Ioi (4 : Fin 5)) = ∅ := by decide
  simp only [Fin.prod_univ_five, he0, he1, he2, he3, he4, hi0, hi1, hi2, hi3, hi4,
    Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty, Finset.mem_insert,
    Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true]
  set d01 := r 1 - r 0
  set d02 := r 2 - r 0
  set d03 := r 3 - r 0
  set d04 := r 4 - r 0
  set d12 := r 2 - r 1
  set d13 := r 3 - r 1
  set d14 := r 4 - r 1
  set d23 := r 3 - r 2
  set d24 := r 4 - r 2
  set d34 := r 4 - r 3
  have h01 : r 0 - r 1 = -d01 := by simp [d01]
  have h02 : r 0 - r 2 = -d02 := by simp [d02]
  have h03 : r 0 - r 3 = -d03 := by simp [d03]
  have h04 : r 0 - r 4 = -d04 := by simp [d04]
  have h12 : r 1 - r 2 = -d12 := by simp [d12]
  have h13 : r 1 - r 3 = -d13 := by simp [d13]
  have h14 : r 1 - r 4 = -d14 := by simp [d14]
  have h23 : r 2 - r 3 = -d23 := by simp [d23]
  have h24 : r 2 - r 4 = -d24 := by simp [d24]
  have h34 : r 3 - r 4 = -d34 := by simp [d34]
  rw [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
  ring

private lemma pQ_gal_range_le_alt :
    letI : Fact ((pQ.map (algebraMap ℚ pQ.SplittingField)).Splits) :=
      ⟨Polynomial.SplittingField.splits pQ⟩
    letI : DecidableEq (pQ.rootSet pQ.SplittingField) := Classical.decEq _
    (Polynomial.Gal.galActionHom pQ pQ.SplittingField).range ≤
      alternatingGroup (pQ.rootSet pQ.SplittingField) := by
  let _ : Fact ((pQ.map (algebraMap ℚ pQ.SplittingField)).Splits) :=
    ⟨Polynomial.SplittingField.splits pQ⟩
  let _ : DecidableEq (pQ.rootSet pQ.SplittingField) := Classical.decEq _
  have hsep : pQ.Separable := pQ_irreducible.separable
  have hcard : Fintype.card (pQ.rootSet pQ.SplittingField) = 5 := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep (Polynomial.SplittingField.splits pQ), pQ_natDegree]
  let e : Fin 5 ≃ pQ.rootSet pQ.SplittingField := (Fintype.equivFinOfCardEq hcard).symm
  let r : Fin 5 → pQ.SplittingField := fun i => (e i).1
  have hrinj : Function.Injective r := Subtype.val_injective.comp e.injective
  have hr_root : ∀ i : Fin 5, aeval (r i) pQ = 0 := fun i =>
    (Polynomial.mem_rootSet.mp (e i).2).2
  have hp_prod : pQ.map (algebraMap ℚ pQ.SplittingField) = ∏ i : Fin 5, (X - C (r i)) := by
    refine monic_eq_prod_X_sub_C _ r (pQ_monic.map _) (by rw [natDegree_map, pQ_natDegree]) hrinj fun i => ?_
    rw [Polynomial.eval_map, ← aeval_def]
    exact hr_root i
  have hdp_prod : ∀ i : Fin 5, aeval (r i) pQ.derivative = ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
    intro i
    have h1 : (pQ.map (algebraMap ℚ pQ.SplittingField)).derivative =
        ∑ k : Fin 5, ∏ j ∈ Finset.univ.erase k, (X - C (r j)) := by
      rw [hp_prod, Polynomial.derivative_prod_finset]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
    have h2 : aeval (r i) pQ.derivative =
        (pQ.map (algebraMap ℚ pQ.SplittingField)).derivative.eval (r i) := by
      rw [Polynomial.derivative_map, Polynomial.eval_map, ← aeval_def]
    rw [h2, h1, Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single i]
    · simp [Polynomial.eval_prod]
    · intro k _ hki
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩) (by simp)
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hq_prod : qQ.map (algebraMap ℚ pQ.SplittingField) =
      ∏ i : Fin 5, (X - C (aeval (r i) pQ.derivative)) := by
    refine monic_eq_prod_X_sub_C _ (fun i => aeval (r i) pQ.derivative)
      (qQ_monic.map _) (by rw [natDegree_map, qQ_natDegree]) ?_ ?_
    · intro i j hij
      exact hrinj (dpQ_inj_on_roots (r i) (r j) (hr_root i) (hr_root j) hij)
    · intro i
      rw [Polynomial.eval_map, ← aeval_def]
      exact qQ_comp_dpQ_eq (r i) (hr_root i)
  have hprod_dp : (∏ i : Fin 5, aeval (r i) pQ.derivative) = 144400 := by
    have hev := congrArg (fun f => f.eval 0) hq_prod
    have hlhs : (qQ.map (algebraMap ℚ pQ.SplittingField)).eval 0 = -144400 := by
      simp [qQ]
    have hrhs : (∏ i : Fin 5, (X - C (aeval (r i) pQ.derivative))).eval 0 =
        -(∏ i : Fin 5, aeval (r i) pQ.derivative) := by
      rw [Polynomial.eval_prod]
      simp [Fin.prod_univ_five]
    rw [hlhs, hrhs] at hev
    exact neg_inj.mp hev.symm
  let δ : pQ.SplittingField := Matrix.det (Matrix.vandermonde r)
  have hδ_sq : δ ^ 2 = (380 : pQ.SplittingField) ^ 2 := by
    have h1 : δ ^ 2 = ∏ i : Fin 5, aeval (r i) pQ.derivative := by
      simp only [hdp_prod]
      exact (prod_erase_eq_vandermonde_sq r).symm
    rw [h1, hprod_dp]
    norm_num
  have hδ_cases : δ = 380 ∨ δ = -380 := sq_eq_sq_iff_eq_or_eq_neg.mp hδ_sq
  have hδ_ne : δ ≠ 0 := by
    rcases hδ_cases with h | h <;> rw [h] <;> norm_num
  rintro π ⟨σ, rfl⟩
  rw [Equiv.Perm.mem_alternatingGroup]
  let τ : Equiv.Perm (Fin 5) := Equiv.permCongr e.symm (Polynomial.Gal.galActionHom pQ pQ.SplittingField σ)
  have hsign_eq : Equiv.Perm.sign (Polynomial.Gal.galActionHom pQ pQ.SplittingField σ) = Equiv.Perm.sign τ :=
    (Equiv.Perm.sign_permCongr e.symm _).symm
  rw [hsign_eq]
  obtain ⟨φ, hφ⟩ := Polynomial.Gal.restrict_surjective pQ pQ.SplittingField σ
  have hσ_r : ∀ i : Fin 5, φ (r i) = r (τ i) := by
    intro i
    have h1 : τ i = e.symm (Polynomial.Gal.galActionHom pQ pQ.SplittingField σ (e i)) := by
      simp [τ, Equiv.permCongr_apply]
    rw [h1]
    change φ (e i).1 = (e (e.symm (Polynomial.Gal.galActionHom pQ pQ.SplittingField σ (e i)))).1
    rw [Equiv.apply_symm_apply]
    have hact := Polynomial.Gal.galActionHom_restrict pQ pQ.SplittingField φ (e i)
    rw [hφ] at hact
    exact hact.symm
  have hσ_δ_fix : φ δ = δ := by
    rcases hδ_cases with h | h
    · rw [h, map_ofNat]
    · rw [h, map_neg, map_ofNat]
  have hσ_δ_sign : φ δ = (Equiv.Perm.sign τ : ℤ) * δ := by
    let ψ : pQ.SplittingField →+* pQ.SplittingField := φ.toRingHom
    have h1 : φ δ = ψ (Matrix.det (Matrix.vandermonde r)) := rfl
    rw [h1, RingHom.map_det]
    have hmat : ψ.mapMatrix (Matrix.vandermonde r) = (Matrix.vandermonde r).submatrix τ id := by
      ext i j
      change φ (r i ^ j.1) = r (τ i) ^ j.1
      rw [map_pow, hσ_r]
    rw [hmat, Matrix.det_permute]
  have heq : ((Equiv.Perm.sign τ : ℤ) : pQ.SplittingField) * δ = 1 * δ := by
    rw [one_mul, ← hσ_δ_sign, hσ_δ_fix]
  have hcast : ((Equiv.Perm.sign τ : ℤ) : pQ.SplittingField) = (1 : pQ.SplittingField) :=
    mul_right_cancel₀ hδ_ne heq
  have hint : (Equiv.Perm.sign τ : ℤ) = 1 := by exact_mod_cast hcast
  exact Units.ext hint

private noncomputable def gF7 : Polynomial (ZMod 7) :=
  X ^ 3 + X ^ 2 + 5 * X + 3

private lemma gF7_monic : gF7.Monic := by
  unfold gF7
  monicity!

private lemma gF7_natDegree : gF7.natDegree = 3 := by
  unfold gF7
  compute_degree!

private lemma gF7_no_root (a : ZMod 7) : gF7.eval a ≠ 0 := by
  unfold gF7
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  fin_cases a <;> decide

private lemma gF7_irreducible : Irreducible gF7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hdeg : gF7.natDegree = 3 := gF7_natDegree
  have hne0 : gF7 ≠ 0 := by intro h; rw [h] at hdeg; simp at hdeg
  have hnu : ¬ IsUnit gF7 := by
    intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨hnu, fun a b hab => ?_⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hne0)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hne0)
  have hsum : a.natDegree + b.natDegree = 3 := by
    rw [← natDegree_mul ha0 hb0, ← hab, hdeg]
  by_contra h
  push Not at h
  have ha_pos : 0 < a.natDegree := by
    by_contra h0
    have h0' : a.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    exact h.1 (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree ha0, h0']; rfl))
  have hb_pos : 0 < b.natDegree := by
    by_contra h0
    have h0' : b.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    exact h.2 (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hb0, h0']; rfl))
  have h1 : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
  rcases h1 with ha1 | hb1
  · rcases Polynomial.exists_root_of_degree_eq_one (by rw [degree_eq_natDegree ha0, ha1]; rfl) with ⟨r, hr⟩
    exact gF7_no_root r (eval_eq_zero_of_dvd_of_eval_eq_zero ⟨b, hab⟩ hr)
  · rcases Polynomial.exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hb0, hb1]; rfl) with ⟨r, hr⟩
    exact gF7_no_root r (eval_eq_zero_of_dvd_of_eval_eq_zero ⟨a, by rw [mul_comm, hab]⟩ hr)

private lemma pZ_map_F7_eq :
    pZ.map (Int.castRingHom (ZMod 7)) = X * (X + 5) * gF7 := by
  have h : pZ.map (Int.castRingHom (ZMod 7)) =
      X ^ 5 + 6 * X ^ 4 + 17 * X ^ 3 + 28 * X ^ 2 + 29 * X + 14 := by
    simp [pZ]
  rw [h, gF7]
  have h17 : (17 : (ZMod 7)[X]) = 3 := by rw [← C_ofNat, ← C_ofNat]; congr 1
  have h28 : (28 : (ZMod 7)[X]) = 0 := by rw [← C_ofNat]; simp [show (28 : ZMod 7) = 0 by decide]
  have h29 : (29 : (ZMod 7)[X]) = 1 := by rw [← C_ofNat, ← C_1]; congr 1
  have h14 : (14 : (ZMod 7)[X]) = 0 := by rw [← C_ofNat]; simp [show (14 : ZMod 7) = 0 by decide]
  have h15 : (15 : (ZMod 7)[X]) = 1 := by rw [← C_ofNat, ← C_1]; congr 1
  have h10 : (10 : (ZMod 7)[X]) = 3 := by rw [← C_ofNat, ← C_ofNat]; congr 1
  have hexp : (X * (X + 5) * (X ^ 3 + X ^ 2 + 5 * X + 3) : (ZMod 7)[X]) =
      X ^ 5 + 6 * X ^ 4 + 10 * X ^ 3 + 28 * X ^ 2 + 15 * X := by ring
  rw [hexp, h17, h28, h29, h14, h15, h10]
  ring

private lemma three_dvd_card_gal : 3 ∣ Nat.card pQ.Gal := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let L := pQ.SplittingField
  have : NumberField L := ⟨⟩
  have : IsGalois ℚ L := ⟨⟩
  let 𝒪 := NumberField.RingOfIntegers L
  have hcard_gal : Nat.card pQ.Gal = Module.finrank ℚ L := IsGalois.card_aut_eq_finrank ℚ L
  have hrank : Module.finrank ℤ 𝒪 = Module.finrank ℚ L := NumberField.RingOfIntegers.rank L
  rw [hcard_gal, ← hrank]
  let I7 : Ideal ℤ := Ideal.span {(7 : ℤ)}
  have hI7_prime : I7.IsPrime := by
    rw [Ideal.span_singleton_prime (by norm_num : (7 : ℤ) ≠ 0)]
    exact Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hI7_max : I7.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Int.prime_iff_natAbs_prime.mpr (by norm_num)).irreducible
  have : Module.Flat ℤ 𝒪 := Module.Flat.of_free
  have : Fintype (I7.primesOver 𝒪) := Fintype.ofFinite _
  rw [← Ideal.sum_ramification_inertia_eq_finrank (R := ℤ) (S := 𝒪) (p := I7)]
  refine Finset.dvd_sum fun q _ => dvd_mul_of_dvd_right ?_ _
  have : q.1.IsPrime := q.2.1
  have : q.1.LiesOver I7 := q.2.2
  have hunder : q.1.under ℤ = I7 := q.2.2.over.symm
  let _ := Localization.AtPrime.algebraOfLiesOver (q.1.under ℤ) q.1
  rw [Ideal.inertiaDeg_def q.1 ℤ]
  have hsep : pQ.Separable := pQ_irreducible.separable
  have hcard : Fintype.card (pQ.rootSet L) = 5 := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep (Polynomial.SplittingField.splits pQ), pQ_natDegree]
  let e : Fin 5 ≃ pQ.rootSet L := (Fintype.equivFinOfCardEq hcard).symm
  let r : Fin 5 → L := fun i => (e i).1
  have hrinj : Function.Injective r := Subtype.val_injective.comp e.injective
  have hr_root : ∀ i : Fin 5, aeval (r i) pQ = 0 := fun i =>
    (Polynomial.mem_rootSet.mp (e i).2).2
  have hr_int : ∀ i : Fin 5, IsIntegral ℤ (r i) := by
    intro i
    refine ⟨pZ, pZ_monic, ?_⟩
    have h1 : Polynomial.eval₂ (algebraMap ℤ L) (r i) pZ = aeval (r i) pQ :=
      eval₂_pZ_eq_aeval_pQ (r i)
    rw [h1]
    exact hr_root i
  let ri : Fin 5 → 𝒪 := fun i => ⟨r i, hr_int i⟩
  have hpZ_prod_O : pZ.map (algebraMap ℤ 𝒪) = ∏ i : Fin 5, (X - C (ri i)) := by
    apply Polynomial.map_injective (algebraMap 𝒪 L) (NumberField.RingOfIntegers.coe_injective)
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ 𝒪 L,
      IsScalarTower.algebraMap_eq ℤ ℚ L, ← Polynomial.map_map]
    have hmapQ : pZ.map (algebraMap ℤ ℚ) = pQ := by
      rw [pQ_eq_map_pZ]; rfl
    rw [hmapQ, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine monic_eq_prod_X_sub_C _ r (pQ_monic.map _) (by rw [natDegree_map, pQ_natDegree]) hrinj fun i => ?_
    rw [Polynomial.eval_map, ← aeval_def]
    exact hr_root i
  let J := q.1.under ℤ
  have h7_zero : (7 : J.ResidueField) = 0 := by
    have hmem : (7 : ℤ) ∈ J := by
      change (7 : ℤ) ∈ q.1.under ℤ
      rw [hunder]
      exact Ideal.subset_span (Set.mem_singleton 7)
    have hmk : Ideal.Quotient.mk J (7 : ℤ) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    have h1 : (7 : J.ResidueField) = algebraMap (ℤ ⧸ J) J.ResidueField (Ideal.Quotient.mk J (7 : ℤ)) := by
      rw [map_ofNat, map_ofNat]
    rw [h1, hmk, map_zero]
  have hchar7 : CharP J.ResidueField 7 := by
    rw [CharP.charP_iff_prime_eq_zero (by norm_num : Nat.Prime 7)]
    exact_mod_cast h7_zero
  let ψ : ZMod 7 →+* J.ResidueField := ZMod.castHom (dvd_refl 7) J.ResidueField
  let ι : J.ResidueField →+* q.1.ResidueField := algebraMap J.ResidueField q.1.ResidueField
  have hcomp_eq : (ι.comp ψ).comp (Int.castRingHom (ZMod 7)) =
      (algebraMap 𝒪 q.1.ResidueField).comp (algebraMap ℤ 𝒪) :=
    RingHom.ext_int _ _
  have hpZ_prod_res : (pZ.map (Int.castRingHom (ZMod 7))).map (ι.comp ψ) =
      ∏ i : Fin 5, (X - C (algebraMap 𝒪 q.1.ResidueField (ri i))) := by
    rw [Polynomial.map_map, hcomp_eq, ← Polynomial.map_map, hpZ_prod_O, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rw [pZ_map_F7_eq] at hpZ_prod_res
  have hg_dvd : gF7.map (ι.comp ψ) ∣ ∏ i : Fin 5, (X - C (algebraMap 𝒪 q.1.ResidueField (ri i))) := by
    rw [← hpZ_prod_res, Polynomial.map_mul]
    exact dvd_mul_left _ _
  have hg_deg : (gF7.map (ι.comp ψ)).natDegree = 3 := by
    rw [gF7_monic.natDegree_map, gF7_natDegree]
  have hg_splits : (gF7.map (ι.comp ψ)).Splits := by
    have hprod_splits : (∏ i : Fin 5, (X - C (algebraMap 𝒪 q.1.ResidueField (ri i)))).Splits :=
      Polynomial.Splits.prod fun i _ => Polynomial.Splits.X_sub_C _
    have hprod_ne : (∏ i : Fin 5, (X - C (algebraMap 𝒪 q.1.ResidueField (ri i)))) ≠ 0 :=
      (Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _).ne_zero
    exact hprod_splits.of_dvd hprod_ne hg_dvd
  rcases hg_splits.exists_eval_eq_zero (by rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hg_deg; simp at hg_deg), hg_deg]; norm_num) with ⟨α, hα⟩
  have hJ_max : J.IsMaximal := by
    change (q.1.under ℤ).IsMaximal
    rw [hunder]
    exact hI7_max
  have hψ_bij : Function.Bijective ψ := by
    have heq1 : (ℤ ⧸ J) ≃+* J.ResidueField :=
      RingEquiv.ofBijective _ J.bijective_algebraMap_quotient_residueField
    have heq2 : (ℤ ⧸ J) ≃+* (ℤ ⧸ I7) := (Ideal.quotientEquivAlgOfEq ℤ hunder).toRingEquiv
    have heq3 : (ℤ ⧸ I7) ≃+* ZMod 7 := Int.quotientSpanNatEquivZMod 7
    let eJ : J.ResidueField ≃+* ZMod 7 := (heq1.symm.trans heq2).trans heq3
    let _ : Fintype J.ResidueField := Fintype.ofEquiv (ZMod 7) eJ.symm.toEquiv
    have hcard_res : Fintype.card J.ResidueField = 7 := by
      rw [Fintype.card_congr eJ.toEquiv]; simp
    exact (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨ψ.injective, by simp [hcard_res]⟩
  let e7 : ZMod 7 ≃+* J.ResidueField := RingEquiv.ofBijective ψ hψ_bij
  have hg_irr_J : Irreducible (gF7.map ψ) :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv e7).toMulEquiv).mpr gF7_irreducible
  have hg_mon_J : (gF7.map ψ).Monic := gF7_monic.map ψ
  have hg_deg_J : (gF7.map ψ).natDegree = 3 := by rw [gF7_monic.natDegree_map, gF7_natDegree]
  have hα_root : aeval α (gF7.map ψ) = 0 := by
    rw [aeval_def, Polynomial.eval₂_map]
    simpa [Polynomial.eval_map, ι] using hα
  have hmin : minpoly J.ResidueField α = gF7.map ψ :=
    (minpoly.eq_of_irreducible_of_monic hg_irr_J hα_root hg_mon_J).symm
  have hα_int : IsIntegral J.ResidueField α := ⟨gF7.map ψ, hg_mon_J, hα_root⟩
  have hfin_adjoin : Module.finrank J.ResidueField (IntermediateField.adjoin J.ResidueField ({α} : Set q.1.ResidueField)) = 3 := by
    rw [IntermediateField.adjoin.finrank hα_int, hmin, hg_deg_J]
  rw [← hfin_adjoin]
  exact ⟨Module.finrank (IntermediateField.adjoin J.ResidueField ({α} : Set q.1.ResidueField)) q.1.ResidueField,
    (Module.finrank_mul_finrank J.ResidueField (IntermediateField.adjoin J.ResidueField ({α} : Set q.1.ResidueField)) q.1.ResidueField).symm⟩

private lemma five_dvd_card_gal : 5 ∣ Nat.card pQ.Gal := by
  let L := pQ.SplittingField
  have : IsGalois ℚ L := ⟨⟩
  have hcard_gal : Nat.card pQ.Gal = Module.finrank ℚ L := IsGalois.card_aut_eq_finrank ℚ L
  rw [hcard_gal]
  have hsplits := Polynomial.SplittingField.splits pQ
  rcases hsplits.exists_eval_eq_zero (by
    rw [Polynomial.degree_map, Polynomial.degree_eq_natDegree (by intro h0; have := pQ_natDegree; rw [h0] at this; simp at this), pQ_natDegree]
    norm_num) with ⟨α, hα⟩
  have hα_root : aeval α pQ = 0 := by simpa [aeval_def, Polynomial.eval_map] using hα
  have hmin : minpoly ℚ α = pQ :=
    (minpoly.eq_of_irreducible_of_monic pQ_irreducible hα_root pQ_monic).symm
  have hfin_adjoin : Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set L)) = 5 := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α), hmin, pQ_natDegree]
  rw [← hfin_adjoin]
  exact ⟨Module.finrank (IntermediateField.adjoin ℚ ({α} : Set L)) L,
    (Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set L)) L).symm⟩

private lemma pQ_gal_range_eq_alt :
    letI : Fact ((pQ.map (algebraMap ℚ pQ.SplittingField)).Splits) :=
      ⟨Polynomial.SplittingField.splits pQ⟩
    letI : DecidableEq (pQ.rootSet pQ.SplittingField) := Classical.decEq _
    (Polynomial.Gal.galActionHom pQ pQ.SplittingField).range =
      alternatingGroup (pQ.rootSet pQ.SplittingField) := by
  let _ : Fact ((pQ.map (algebraMap ℚ pQ.SplittingField)).Splits) :=
    ⟨Polynomial.SplittingField.splits pQ⟩
  let _ : DecidableEq (pQ.rootSet pQ.SplittingField) := Classical.decEq _
  have hle : (Polynomial.Gal.galActionHom pQ pQ.SplittingField).range ≤
      alternatingGroup (pQ.rootSet pQ.SplittingField) := pQ_gal_range_le_alt
  have hinj : Function.Injective (Polynomial.Gal.galActionHom pQ pQ.SplittingField) :=
    Polynomial.Gal.galActionHom_injective pQ pQ.SplittingField
  have hcard_H : Nat.card (Polynomial.Gal.galActionHom pQ pQ.SplittingField).range = Nat.card pQ.Gal := by
    let f : pQ.Gal → (Polynomial.Gal.galActionHom pQ pQ.SplittingField).range :=
      fun σ => ⟨Polynomial.Gal.galActionHom pQ pQ.SplittingField σ, σ, rfl⟩
    have hbij : Function.Bijective f :=
      ⟨fun a b h => hinj (Subtype.ext_iff.mp h), fun ⟨_, σ, hσ⟩ => ⟨σ, Subtype.ext hσ⟩⟩
    exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm
  have h15_dvd : 15 ∣ Nat.card (Polynomial.Gal.galActionHom pQ pQ.SplittingField).range := by
    rw [hcard_H]
    exact (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 3 5) three_dvd_card_gal five_dvd_card_gal)
  have hsep : pQ.Separable := pQ_irreducible.separable
  have hcard_roots : Fintype.card (pQ.rootSet pQ.SplittingField) = 5 := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep (Polynomial.SplittingField.splits pQ), pQ_natDegree]
  let e : pQ.rootSet pQ.SplittingField ≃ Fin 5 := Fintype.equivFinOfCardEq hcard_roots
  let eAlt : alternatingGroup (pQ.rootSet pQ.SplittingField) ≃* alternatingGroup (Fin 5) :=
    { toFun := fun g => ⟨Equiv.permCongr e g.1, by
        rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_permCongr]
        exact Equiv.Perm.mem_alternatingGroup.mp g.2⟩
      invFun := fun g => ⟨Equiv.permCongr e.symm g.1, by
        rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_permCongr]
        exact Equiv.Perm.mem_alternatingGroup.mp g.2⟩
      left_inv := fun g => Subtype.ext (by ext x; simp)
      right_inv := fun g => Subtype.ext (by ext x; simp)
      map_mul' := fun a b => Subtype.ext (by simp) }
  have hcard_alt : Nat.card (alternatingGroup (pQ.rootSet pQ.SplittingField)) = 60 := by
    rw [Nat.card_congr eAlt.toEquiv]
    have h2 : 2 * Fintype.card (alternatingGroup (Fin 5)) = Fintype.card (Equiv.Perm (Fin 5)) :=
      two_mul_card_alternatingGroup
    rw [Fintype.card_eq_nat_card, Fintype.card_perm, Fintype.card_fin] at h2
    have h120 : Nat.factorial 5 = 120 := by decide
    rw [h120] at h2
    omega
  let K : Subgroup (alternatingGroup (pQ.rootSet pQ.SplittingField)) :=
    (Polynomial.Gal.galActionHom pQ pQ.SplittingField).range.subgroupOf (alternatingGroup (pQ.rootSet pQ.SplittingField))
  have hcard_K : Nat.card K = Nat.card (Polynomial.Gal.galActionHom pQ pQ.SplittingField).range := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hK_mul : K.index * Nat.card K = 60 := by
    rw [← hcard_alt, mul_comm, Subgroup.card_mul_index]
  have hidx_le : K.index ≤ 4 := by
    rcases h15_dvd with ⟨m, hm⟩
    rw [← hcard_K] at hm
    rw [hm] at hK_mul
    have hm_pos : 0 < m := by
      by_contra h0
      have : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [this] at hK_mul; simp at hK_mul
    nlinarith
  have hK_top : K = ⊤ := by
    by_contra hne
    have hsimple : IsSimpleGroup (alternatingGroup (pQ.rootSet pQ.SplittingField)) :=
      eAlt.isSimpleGroup
    let φ : alternatingGroup (pQ.rootSet pQ.SplittingField) →*
        Equiv.Perm (alternatingGroup (pQ.rootSet pQ.SplittingField) ⧸ K) :=
      MulAction.toPermHom _ _
    have hker_ne_top : φ.ker ≠ ⊤ := by
      intro htop
      apply hne
      rw [eq_top_iff]
      intro g _
      have hg : g ∈ φ.ker := htop ▸ Subgroup.mem_top g
      rw [MonoidHom.mem_ker] at hg
      have hact := Equiv.Perm.ext_iff.mp hg ((1 : alternatingGroup (pQ.rootSet pQ.SplittingField)) : alternatingGroup (pQ.rootSet pQ.SplittingField) ⧸ K)
      change ((g * 1 : alternatingGroup (pQ.rootSet pQ.SplittingField)) : alternatingGroup (pQ.rootSet pQ.SplittingField) ⧸ K) =
        ((1 : alternatingGroup (pQ.rootSet pQ.SplittingField)) : alternatingGroup (pQ.rootSet pQ.SplittingField) ⧸ K) at hact
      rw [mul_one, QuotientGroup.eq] at hact
      simpa using hact
    have hker_bot : φ.ker = ⊥ :=
      (hsimple.eq_bot_or_eq_top_of_normal φ.ker).resolve_right hker_ne_top
    have hφ_inj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
    have hcard_le : Nat.card (alternatingGroup (pQ.rootSet pQ.SplittingField)) ≤
        Nat.card (Equiv.Perm (alternatingGroup (pQ.rootSet pQ.SplittingField) ⧸ K)) :=
      Nat.card_le_card_of_injective φ hφ_inj
    let _ : DecidableEq (alternatingGroup (pQ.rootSet pQ.SplittingField) ⧸ K) := Classical.decEq _
    let _ : Fintype (alternatingGroup (pQ.rootSet pQ.SplittingField) ⧸ K) := Fintype.ofFinite _
    have hcard_perm : Nat.card (Equiv.Perm (alternatingGroup (pQ.rootSet pQ.SplittingField) ⧸ K)) = (K.index).factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
    rw [hcard_alt, hcard_perm] at hcard_le
    have hfac : (K.index).factorial ≤ 24 := by
      interval_cases h : K.index <;> decide
    omega
  apply le_antisymm hle
  intro g hg
  have : (⟨g, hg⟩ : alternatingGroup (pQ.rootSet pQ.SplittingField)) ∈ K := hK_top ▸ Subgroup.mem_top _
  exact this

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨10, graphDDEF, pQ, graphDDEF_connected, pQ_monic, pQ_natDegree, pQ_irreducible, ?_, ?_, ?_⟩
  · rw [domPoly_eq]
    exact dvd_mul_left pQ _
  · let _ : Fact ((pQ.map (algebraMap ℚ pQ.SplittingField)).Splits) :=
      ⟨Polynomial.SplittingField.splits pQ⟩
    exact Polynomial.Gal.galActionHom_injective pQ pQ.SplittingField
  · exact pQ_gal_range_eq_alt
