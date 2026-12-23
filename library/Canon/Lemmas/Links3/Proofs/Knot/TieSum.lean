import Canon.Lemmas.Links3.Proofs.Knot.PrimeKnot
import Canon.Other.Proofs.Lemmas.Knot.Tie.ConnectedSum

/-!
# Sums formed by tying are connected sums

The proof ties a long knot of one knot into a chart of another knot. Up to isotopy the results are
the connected sums of both knots.
-/

namespace Published3.Links

open scoped Manifold

/-- A knot is a connected sum of two knots if and only if it is isotopic to a sum formed by
tying. -/
theorem exists_isTieSum_iff {K₁ K₂ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    (∃ M, Canon.Tie.IsTieSum K₁.toPeriodOneKnot K₂.toPeriodOneKnot M ∧
      M.1.IsIsotopic K.toPeriodOneKnot.1) ↔ Knot.IsConnectedSum K₁ K₂ K := by
  rw [← isConnectedSum_toPeriodOneKnot_iff]
  constructor
  · rintro ⟨M, hM, h⟩
    exact Canon.Link.IsConnectedSum.congr (Canon.Knot.IsConnectedSum.of_isTieSum hM)
      (Canon.Link.isIsotopic_refl _) (Canon.Link.isIsotopic_refl _) h
  · intro h
    obtain ⟨M, hM⟩ := Canon.Tie.exists_isTieSum_pair K₁.toPeriodOneKnot K₂.toPeriodOneKnot
    exact ⟨M, hM, (Canon.Tie.isIsotopic_of_isConnectedSum h hM).symm⟩

end Published3.Links
