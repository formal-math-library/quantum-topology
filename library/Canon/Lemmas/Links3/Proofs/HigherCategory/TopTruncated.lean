import Canon.HigherFusion.Condensation.Proofs.Truncation.TruncatedMap
import Canon.Lemmas.SharedLemmasB.TruncatedNCategories
import Canon.Lemmas.Links3.Proofs.HigherCat.NFold
import Canon.Other.Proofs.HigherCategory.SegalSpace.Truncated

/-!
# n-categories by strict mapping spaces

Some proofs say that the top morphisms of a multi-simplicial space form sets by going through its
strict mapping spaces, the fibres of source and target. The official notions go through the spaces
of arrows, the homotopy fibres. For an injectively fibrant space the two conditions are the same, so
that with completeness they single out the n-categories.

## Main results

* `Published3.Links.TopTruncated.isHomotopyDiscrete_iff`: for single spaces.
* `Published3.Links.TopTruncated.isTopTruncated_iff_hasTruncatedCells`
* `Published3.Links.TopTruncated.isNCategory_iff`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Canon (IsInjectivelyFibrant)
open HigherFusion.Condensation

namespace Published3.Links.TopTruncated

variable {n : ℕ}

/-- A space is weakly equivalent to a set exactly when it is weakly equivalent to its set of path
components. -/
theorem isHomotopyDiscrete_iff (K : SSet.{0}) :
    Canon.IsHomotopyDiscrete K ↔ IsHomotopicallyDiscrete K :=
  (exists₂_congr fun _ f => Bridge.isWeakEquivalence_iff f).trans
    (isWeakEquivalence_toComponents_iff_exists K).symm

/-- The spaces of top morphisms, as homotopy fibres, are sets exactly when the identity is a
truncated map. -/
theorem isTruncatedMap_id_iff {X : NUpleSimplicialSpace.{0} n}
    (hX : ∀ k, SSet.KanComplex (X.obj k)) : IsTruncatedMap (𝟙 X) ↔ HasTruncatedCells 0 X := by
  induction n with
  | zero =>
    have := hX (op (zeroIndex 0))
    exact (isTruncatedMap_id_iff_isHomotopicallyDiscrete X).trans
      (SharedLemmasB.TruncatedNCategories.isHomotopicallyDiscrete_iff _)
  | succ n ih =>
    refine forall₂_congr fun x y => ?_
    rw [homSpaceMap_id]
    exact ih (kanComplex_homSpace_obj hX x y)

/-- **The top morphisms of an injectively fibrant space form sets by strict mapping spaces exactly
when they do by spaces of arrows.** -/
theorem isTopTruncated_iff_hasTruncatedCells {X : Canon.MultiSimplicialSpace.{0} n}
    (hX : IsInjectivelyFibrant X) : X.IsTopTruncated ↔ HasTruncatedCells 0 X := by
  induction n with
  | zero =>
    have := hX.kanComplex_obj (op (zeroIndex 0))
    exact (isHomotopyDiscrete_iff _).trans
      (SharedLemmasB.TruncatedNCategories.isHomotopicallyDiscrete_iff _)
  | succ n ih =>
    refine forall₂_congr fun x y => ?_
    have hH := Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom x y hX
    have hK := hH.kanComplex_obj
    have hK' := kanComplex_homSpace_obj hX.kanComplex_obj x y
    rw [ih hH, ← isTruncatedMap_id_iff hK, ← isTruncatedMap_id_iff hK']
    exact ⟨isTruncatedMap_id_map_of_levelwise (homTo X x y) hK hK' (isWeakEquivalence_homTo hX x y),
      isTruncatedMap_id_of_levelwise (homTo X x y) hK hK' (isWeakEquivalence_homTo hX x y)⟩

/-- **The n-categories are the complete n-fold Segal spaces whose top morphisms form sets**, among
the injectively fibrant spaces. -/
theorem isNCategory_iff {X : Canon.MultiSimplicialSpace.{0} n} (hX : IsInjectivelyFibrant X) :
    IsNCategory X ↔ X.IsCompleteNFoldSegalSpace ∧ X.IsTopTruncated :=
  (SharedLemmasB.TruncatedNCategories.isNCategory_iff X).trans
    (and_congr (NFoldSegal.isCompleteNFoldSegalSpace_iff X).symm
      (isTopTruncated_iff_hasTruncatedCells hX).symm)

end Published3.Links.TopTruncated
