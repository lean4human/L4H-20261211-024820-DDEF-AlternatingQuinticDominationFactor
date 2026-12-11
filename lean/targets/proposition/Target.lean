import Mathlib

def wishpool_target_prop : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (p : Polynomial ℚ),
    let dominationPolynomial : Polynomial ℚ := by
      classical
      exact Finset.sum
        ((Finset.univ : Finset (Fin n)).powerset.filter
          (fun S => ∀ v : Fin n, v ∈ S ∨ ∃ w ∈ S, G.Adj v w))
        (fun S => (Polynomial.X : Polynomial ℚ) ^ S.card)
    G.Connected ∧ p.Monic ∧ p.natDegree = 5 ∧ Irreducible p ∧
      p ∣ dominationPolynomial ∧
      letI : Fact ((p.map (algebraMap ℚ p.SplittingField)).Splits) :=
        ⟨Polynomial.SplittingField.splits p⟩
      letI : DecidableEq (p.rootSet p.SplittingField) := Classical.decEq _
      Function.Injective (Polynomial.Gal.galActionHom p p.SplittingField) ∧
        (Polynomial.Gal.galActionHom p p.SplittingField).range =
          alternatingGroup (p.rootSet p.SplittingField)
