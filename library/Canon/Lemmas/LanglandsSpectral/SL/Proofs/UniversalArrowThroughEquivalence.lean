import Canon.Bridge.Proofs.InfinityCat.Equivalence.ColimitGenerated
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.Proofs.UniversalArrowModels
import Canon.Lemmas.InfinityCat.UniversalArrowFullyFaithful

/-!
# Universal arrows through a fully faithful composite

Let `U` be a functor such that `s ≫ U` is fully faithful and let `B` be an object whose image is
that of a value of `s ≫ U`.  If `U` is an equivalence on the mapping spaces from `B` to the
values of `s`, then `B` has a universal arrow to `s` that `U` sends to an invertible edge.

## Main results

* `LanglandsSpectral.exists_isUniversalArrow_through_equivalence`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)

namespace LanglandsSpectral

variable {X Y D : SSet.{u}} [Quasicategory X] [Quasicategory Y] [Quasicategory D] {U : X ⟶ Y}
  {s : D ⟶ X}

/-- An edge that `U` makes invertible is universal to `s` when `s ≫ U` is fully faithful and `U`
is an equivalence on the mapping spaces from its source to the values of `s`. -/
theorem isUniversalArrow_of_isInvertibleEdge_map (hsU : IsFullyFaithful (s ≫ U)) {B : X _⦋0⦌}
    {a : D _⦋0⦌}
    (hB : ∀ y, InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap U B (s.app _ y)))
    {η : Edge B (s.app _ a)} (hη : InfinityCat.IsInvertibleEdge (η.map U)) :
    InfinityCat.IsUniversalArrow s η := by
  refine InfinityCat.IsUniversalArrow.of_map_of_isHomotopyEquivalence hB ?_
  let e : Edge (U.app _ B) ((s ≫ U).app _ a) := η.map U
  have : IsIso (HomotopyCategory.homMk e.toTruncated) := (isInvertibleEdge_iff_isIso_class e).1 hη
  exact (isUniversalArrow_id_of_isHomotopyEquivalence (s ≫ U)
      (isFullyFaithful_iff.1 hsU a)).precomp_of_isIso e
    (e' := e) ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _))

/-- An object with the image of a value has a universal arrow made invertible by `U`. -/
theorem exists_isUniversalArrow_through_equivalence (hsU : IsFullyFaithful (s ≫ U)) {B : X _⦋0⦌}
    (hB : ∀ y, InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap U B (s.app _ y)))
    {a : D _⦋0⦌} (u : Edge (U.app _ B) ((s ≫ U).app _ a)) (hu : InfinityCat.IsInvertibleEdge u) :
    ∃ η : Edge B (s.app _ a),
      InfinityCat.IsUniversalArrow s η ∧ InfinityCat.IsInvertibleEdge (η.map U) := by
  obtain ⟨η, hη⟩ := exists_edge_homMk_map_eq U (hB a) u
  have h : InfinityCat.IsInvertibleEdge (η.map U) := by
    refine (isInvertibleEdge_iff_isIso_class _).2 ?_
    rw [hη]
    exact (isInvertibleEdge_iff_isIso_class u).1 hu
  exact ⟨η, isUniversalArrow_of_isInvertibleEdge_map hsU hB h, h⟩

end LanglandsSpectral
