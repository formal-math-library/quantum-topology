import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.WordPieces
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Perverse.Pieces
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.RankBases

/-!
# Perversity of the pieces of a coloured diagram

## Main results

* `FurtherNotions.WebsterWilliamson.hasRankDegrees_wordPiece`: the degrees of the pieces of the weight
  filtration on the strata.
* `FurtherNotions.WebsterWilliamson.hasPerverseDegrees_wordPiece`: the pieces are perverse, after shifts
  by their degrees.
-/

open CategoryTheory DerivedCategory WebsterWilliamson StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)} {I : Levels μ w} {k : Type}
  [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {O : Type} [CommRing O]
  [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O]
  (h : HasRankBases ℓ (fun t ↦ (letterCorner μ w t).map k) (fun t ↦ I t)
    (-∑ t, ((I t : ℕ) * ((I t : ℕ) - letterSign w t) : ℤ)) (wordPiece k F ℓ O I))

include h

/-- The pieces of a coloured diagram have the degrees that the ranks of the square blocks of the
letters determine. -/
theorem hasRankDegrees_wordPiece : HasRankDegrees (fun t ↦ (letterCorner μ w t).map k)
    (letterSign w) (fun t ↦ I t) (wordPiece k F ℓ O I) where
  restriction ha _ hj := h.restriction ha hj
  support ha _ hj := by
    obtain ⟨s, -, ⟨e⟩⟩ := nonempty_wordPiece_iso k F ℓ O I
    exact isZero_closedCohomology_of_iso_kernelPiece (injective_letterCorner μ w)
      (q := Units.map (algebraMap ℤ_[ℓ] O).toMonoidHom (isUnit_natCard k ℓ).unit) (by simp) e ha hj

/-- **The pieces of a coloured diagram are perverse** up to shifts. -/
theorem hasPerverseDegrees_wordPiece :
    HasPerverseDegrees ℓ (((toSystem _ F O).mapDerivedPlus.obj (wordPiece k F ℓ O I))⟦
      (Nat.card (blockSubgroup.Place (colouredWeb μ w).vertex) - I.degree : ℤ)⟧) := by
  obtain ⟨s, -, ⟨e⟩⟩ := nonempty_wordPiece_iso k F ℓ O I
  rw [← sum_letterSign]
  exact hasPerverseDegrees_of_iso_kernelPiece (injective_letterCorner μ w)
    (letterCorner_edge_col μ w) (le_letterSize I)
    (q := Units.map (algebraMap ℤ_[ℓ] O).toMonoidHom (isUnit_natCard k ℓ).unit) (by simp) e
    (hasRankDegrees_wordPiece h)

end FurtherNotions.WebsterWilliamson
