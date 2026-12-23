import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedInitial
import Canon.Bridge.Proofs.InfinityCat.Presheaves.UniversalInitial
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.Proofs.SpaceElements.PointedSpaces
import Canon.Lemmas.InfinityCat.Proofs.UniversalArrowModels
import Canon.Lemmas.InfinityCat.StronglyInitialEquivalence
import Canon.Lemmas.InfinityCat.Transport.UliftColimit
import Canon.Models.FinalPoint.Vertex

/-!
# The point is an initial element of the spaces

Let `p` be a fully faithful diagram of spaces on a small infinity-category.  A point of a value of
`p` that is a final space, so a contractible one, is an initial object of the elements of `p`: the
elements are the base change of the slice of spaces under the point, and there an arrow from the
point to a final space is invertible, so it is a universal arrow to `p`.

See more: Lurie, *Higher topos theory*, Proposition 3.3.2.6, for the opposite fibration.

## Main results

* `InfinityCat.isStronglyInitial_of_isFullyFaithful`: arrows between final objects as initial
  vertices of a slice.
* `InfinityCat.SpaceElements.isStronglyInitial_inclusion`: points of final values.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

/-- In the base change along a fully faithful map of the slice under a final object, a vertex over a
final object is initial. -/
theorem isStronglyInitial_of_isFullyFaithful {X D S : SSet.{u}} [Quasicategory D] [Quasicategory S]
    {q : X ⟶ D} {G : D ⟶ S} {s : S _⦋0⦌} {t : X ⟶ altSliceUnder s}
    (sq : IsPullback t q (altSlice.forget _) G) (hG : IsFullyFaithful G) (hs : IsStronglyFinal s)
    {x : X _⦋0⦌} (hx : IsStronglyFinal (G.app _ (q.app _ x))) : IsStronglyInitial x := by
  let η : Edge s (G.app _ (q.app _ x)) :=
    Edge.mk (SSet.yonedaEquiv (altSliceUnder.edge (t.app _ x)))
      ((δ_yonedaEquiv_eq_app _ 1).trans (altSliceUnder.edge_app_zero _))
      (((δ_yonedaEquiv_eq_app _ 0).trans (altSliceUnder.forget_app _).symm).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) x))
  have hη : η.edge = SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ altSlice.family t) := by
    obtain ⟨H, h₀, rfl⟩ := altSliceUnder.exists_mk_eq t
    rw [altSliceUnder.family_mk, ← altSliceUnder.edge_mk H h₀]
    rfl
  have : IsIso (HomotopyCategory.homMk η.toTruncated) :=
    (isInvertibleEdge_iff_isIso_class η).1 (hs.isInvertibleEdge hx η)
  exact isStronglyInitial_of_isUniversalArrow sq hη
    ((isUniversalArrow_id_of_isHomotopyEquivalence G (isFullyFaithful_iff.1 hG _)).precomp_of_isIso
      η
      ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)))

open InfinityFoundations in
/-- **The point is an initial element.**  A point of a final value of a fully faithful diagram of
spaces is an initial object of the elements of the diagram. -/
theorem SpaceElements.isStronglyInitial_inclusion {B : SSet.{u}} [Quasicategory B]
    {p : SSet.uliftFunctor.{u + 1, u}.obj B ⟶ infinityCategoryOfSpaces.{u}}
    (hp : IsFullyFaithful p) {k : B _⦋0⦌} (hk : IsStronglyFinal (p.app _ ⟨k⟩))
    (x : (Spaces.space (p.app _ ⟨k⟩)) _⦋0⦌) :
    IsStronglyInitial ((spaceElements.inclusion p k).app _ x) := by
  have : Quasicategory kanComplexNerve.{u} := quasicategory_infinityCategoryOfSpaces
  have := (leftFibrations_spaceElementsProj p).innerFibration
  have : Quasicategory (spaceElements p) := quasicategory_of_innerFibration (spaceElements.proj p)
  have := (leftFibrations_classifiedFibration_proj p).innerFibration
  have : Quasicategory (classifiedFibration p) :=
    quasicategory_of_innerFibration (classifiedFibration.proj p)
  have he := isEquivalenceOver_comparison p
  rw [← isStronglyInitial_ulift_iff.{u + 1}]
  refine he.isEquivalence.isStronglyInitial_of_app (isStronglyInitial_of_isFullyFaithful
    (IsPullback.of_hasPullback p pointedSpacesProjection).flip hp
      ((isStronglyFinal_iff_isHomTerminal _).2 isHomTerminal_pt)
        ((congrArg (fun v => IsStronglyFinal (p.app _ v)) ?_).mpr hk))
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app he.1 (op ⦋0⦌)) _).trans (ULift.ext _ _ ?_)
  change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 ≫ 𝟙 _).op k = k
  rw [SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 ≫ 𝟙 _) (𝟙 _)]
  exact Functor.map_id_apply B _ k

end InfinityCat
