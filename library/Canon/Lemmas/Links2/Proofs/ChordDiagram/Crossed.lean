import Canon.Lemmas.Links2.Proofs.ChordDiagram.Unframed
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.CrossedChords
import Canon.Published2.ChordDiagram.CrossedCoefficient

/-!
# Two crossed chords

The chord diagram of two crossed chords on a circle, and the functional that reads its coefficient
in combinations of unframed diagrams with two chords, are in the proofs the official ones.
-/

open Canon.FiniteType (Skeleton ChordSpace)

namespace Published2.Links.ChordDiagram

open _root_.ChordDiagram

/-- The diagram of two crossed chords of the proofs is the official one. -/
theorem ofOther_crossedChords :
    OnCircles.ofOther Canon.Kontsevich.crossedChords = CrossedChords.crossed :=
  OnCircles.ofOther_mk_eq _ _ Fin.val Fin.val_injective (by decide)

/-- For every combination of unframed chord diagrams with two chords on the circle the coefficient
of two crossed chords is the official one. -/
theorem crossedCoeff_eq (x : ChordSpace ℂ Skeleton.circle 2) :
    Canon.Kontsevich.crossedCoeff x = CrossedChords.coefficient ℂ (unframedEquiv 1 2 ℂ x) := by
  refine LinearMap.congr_fun (g := CrossedChords.coefficient ℂ ∘ₗ Space.ofUnframed 1 2 ℂ)
    (ChordSpace.linearMap_ext fun D ↦ ?_) x
  rw [LinearMap.comp_apply, Space.ofUnframed_ofDiagram, Canon.Kontsevich.crossedCoeff,
    ChordSpace.lift_ofDiagram, Canon.Kontsevich.crossedIndicator]
  refine Eq.trans ?_ (Submodule.liftQ_apply _ _ _).symm
  rw [Finsupp.lapply_apply, Finsupp.single_apply, ← ofOther_crossedChords]
  exact if_congr OnCircles.ofOther_injective.eq_iff.symm rfl rfl

end Published2.Links.ChordDiagram
