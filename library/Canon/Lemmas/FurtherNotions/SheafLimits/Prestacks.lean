import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.LinearSheaves.Action
import Canon.Lemmas.FurtherNotions.SheafLimits.FibrationsAlong

/-!
# Left fibrations over the dg points of the point

A dg point of the point is a dg algebra, and dg algebras are equivalent to animated algebras.  So a
left fibration over the dg points of the point comes from a prestack `P`: it receives an
equivalence from the dg points of `P`, and the maps from a prestack `Z` to `P` are the maps from the
dg points of `Z` to the fibration, over the dg points of the point.

## Main definitions and results

* `FurtherNotions.SheafLimits.overPoint Z`: the dg points of `Z`, over those of the point.
* `FurtherNotions.SheafLimits.pointsMap Z P`: maps of prestacks act on them.
* `FurtherNotions.SheafLimits.exists_prestack_of_leftFibrations`: the prestack of a left fibration.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory SimplicialCategory
open Opposite InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace FurtherNotions.SheafLimits

variable {k : Type u} [CommRing k]

/-- The dg points of a prestack, over those of the point. -/
abbrev overPoint (Z : Prestack k) : Over (dgPoints (point k) : SSet.{u + 1}) :=
  Over.mk (dgPointsMap (toPoint Z))

/-- Simplices of maps of prestacks, as simplices of maps of dg points over those of the point. -/
def pointsMap (Z P : Prestack k) : sHom Z P ⟶ sHom (overPoint Z) (overPoint P) :=
  Subfunctor.lift (dgPointsSHom Z P) (by
    rintro d _ ⟨σ, rfl⟩ m f
    ext (x : (dgPoints Z : SSet.{u + 1}).obj m)
    have h := ConcreteCategory.congr_hom (σ.2 m f) x.1.1
    exact Subtype.ext (Prod.ext h rfl))

/-- A dg point of the point is its algebra. -/
theorem isIso_algebra_point : IsIso (dgPoints.algebra (point k)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun d => (isIso_iff_bijective _).2 ⟨?_, fun R => ⟨⟨((toAnimated k).app d R, R), rfl⟩, rfl⟩⟩
  rintro ⟨⟨a, R⟩, h⟩ ⟨⟨b, S⟩, h'⟩ (rfl : R = S)
  exact Subtype.ext (Prod.ext (Eq.trans h h'.symm) rfl)

/-- **Left fibrations over the dg points of the point come from prestacks.** -/
theorem exists_prestack_of_leftFibrations (hT : IsEquivalence (toAnimated k))
    {E : Over (dgPoints (point k) : SSet.{u + 1})} (hE : leftFibrations E.hom) :
    ∃ (P : Prestack k) (e : overPoint P ⟶ E), ∀ Z : Prestack k,
      HigherCat.IsWeakEquivalence
        (pointsMap Z P ≫ eHomWhiskerLeft SSet.{u + 1} (overPoint Z) e) := by
  let b : (dgPoints (point k) : SSet.{u + 1}) ⟶ DGAlgebra k := dgPoints.algebra (point k)
  have : IsIso b := isIso_algebra_point
  have hEb : leftFibrations (E.hom ≫ b) :=
    leftHornInclusions.rlp.comp_mem _ _ hE (MorphismProperty.rlp_of_isIso _ b)
  obtain ⟨P, e, he⟩ := exists_leftFibration_along hT ⟨Over.mk (E.hom ≫ b), hEb⟩
  let e₀ : (dgPoints P : SSet.{u + 1}) ⟶ E.left := e.hom.left
  have he₀ : e₀ ≫ E.hom = dgPointsMap (toPoint P) := (cancel_mono b).1
    ((Category.assoc _ _ _).trans ((Over.w e.hom).trans (dgPointsMap_algebra (toPoint P)).symm))
  refine ⟨P, Over.homMk e₀ he₀, fun Z => ?_⟩
  let c : sHom (overPoint Z) E ⟶
      overSHom (InfinityFoundations.pullbackOver (toAnimated k) Z.obj) (Over.mk (E.hom ≫ b)) :=
    Subfunctor.lift (overSHomFibre (overPoint Z) E).ι (by
      rintro d _ ⟨σ, rfl⟩ m f
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ b.app m) (σ.2 m f)))
  have hc : IsIso c := by
    rw [NatTrans.isIso_iff_isIso_app]
    refine fun d => (isIso_iff_bijective _).2 ⟨fun _ _ h => Subtype.ext
      (congrArg (fun z : (overSHom _ (Over.mk (E.hom ≫ b))).obj d => z.1) h),
      fun σ => ⟨⟨σ.1, fun m f => (cancel_mono (b.app m)).1 ?_⟩, rfl⟩⟩
    exact (Category.assoc _ _ _).trans (σ.2 m f)
  exact (HigherCat.isWeakEquivalence_of_isIso c).of_comp_right (he Z)

end FurtherNotions.SheafLimits
