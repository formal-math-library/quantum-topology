import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassicalPointsMap
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CechImage
import Canon.Lemmas.InfinityCat.ElementsOver
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Descent along an atlas that reaches every point

For an object `a₀` of a prestack in groupoids, the dg points of its de Rham prestack with a map
from `a₀` are the dg points of the de Rham prestack of the affine scheme of `a₀`, over it.  When
every point receives a map from `a₀`, coCartesian sections on the dg points descend along the Čech
nerve of this atlas.

## Main definitions and results

* `DerivedGeometry.ClassicalPrestack.slicePoints X a₀`: the atlas on dg points;
* `DerivedGeometry.ClassicalPrestack.leftFibrations_slicePoints`;
* `DerivedGeometry.ClassicalPrestack.descends_cechNerve_slicePoints`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k)

/-- The maps out of a point, as a functor. -/
abbrev mapsFrom (a₀ : X.obj) : X.obj ⥤ Type (u + 1) :=
  coyoneda.obj (op a₀) ⋙ uliftFunctor.{u + 1}

/-- The dg points with a map from a point: the atlas. -/
def slicePoints (a₀ : X.obj) :
    pullback (classicalPoints X) (nerveMap (CategoryOfElements.π (X.mapsFrom a₀))) ⟶
      (Prestack.dgPoints X.deRham : SSet.{u + 1}) :=
  pullback.fst _ _

/-- The atlas is a left fibration. -/
theorem leftFibrations_slicePoints (a₀ : X.obj) : SSet.leftFibrations (slicePoints X a₀) :=
  MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _
    (InfinityCat.leftFibrations_nerveMap_π _)

/-- The atlas reaches a dg point exactly when the point receives a map from `a₀`. -/
theorem mem_imageVertices_slicePoints_iff (a₀ : X.obj)
    (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) :
    y ∈ imageVertices (slicePoints X a₀) ↔
      Nonempty (a₀ ⟶ ((classicalPoints X).app _ y : ComposableArrows X.obj 0).obj 0) := by
  let π := nerveMap (CategoryOfElements.π (X.mapsFrom a₀))
  constructor
  · rintro ⟨z, rfl⟩
    let w := (pullback.snd (classicalPoints X) π).app _ z
    have h : π.app _ w = (classicalPoints X).app _ ((slicePoints X a₀).app _ z) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := classicalPoints X)
        (g := π)) _) z).symm
    rw [← h]
    exact ⟨((w : ComposableArrows (X.mapsFrom a₀).Elements 0).obj 0).2.down⟩
  · rintro ⟨f⟩
    let w : (nerve (X.mapsFrom a₀).Elements) _⦋0⦌ :=
      nerveEquiv.symm (⟨_, ULift.up f⟩ : (X.mapsFrom a₀).Elements)
    have h : SSet.yonedaEquiv.symm y ≫ classicalPoints X = SSet.yonedaEquiv.symm w ≫ π := by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      refine congrArg SSet.yonedaEquiv.symm ?_
      exact (ComposableArrows.ext₀ (F := (classicalPoints X).app _ y) (G := π.app _ w) rfl)
    refine ⟨SSet.yonedaEquiv (pullback.lift _ _ h), ?_⟩
    rw [← SSet.yonedaEquiv_comp, slicePoints, pullback.lift_fst, Equiv.apply_symm_apply]

/-- **Descent along the atlas.**  If every dg point receives a map from `a₀`, coCartesian sections
descend along the Čech nerve of the atlas. -/
theorem descends_cechNerve_slicePoints {M S : SSet.{u + 1}} [Quasicategory S] {q : M ⟶ S}
    [Quasicategory (Prestack.dgPoints X.deRham : SSet.{u + 1})] (hq : IsCoCartesianFibration q)
    (v : (Prestack.dgPoints X.deRham : SSet.{u + 1}) ⟶ S) (a₀ : X.obj)
    (ha : ∀ y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌,
      Nonempty (a₀ ⟶ ((classicalPoints X).app _ y : ComposableArrows X.obj 0).obj 0)) :
    MarkedPair.Descends q v (strictCechNerve.augmentation (slicePoints X a₀)) := by
  let W := InfinityCat.fullSubcomplex (Prestack.dgPoints X.deRham : SSet.{u + 1})
    (imageVertices (slicePoints X a₀))
  have : IsIso W.ι := by
    have : ∀ n, IsIso (W.ι.app n) := fun n => (isIso_iff_bijective _).2
      ⟨fun _ _ h => Subtype.ext h,
        fun x => ⟨⟨x, fun v => (mem_imageVertices_slicePoints_iff X a₀ _).2 (ha _)⟩, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  have h := MarkedPair.Descends.comp (MarkedPair.descends_of_isIso (v := v) hq.1 W.ι)
    (descends_lift_augmentation hq (leftFibrations_slicePoints X a₀) (W.ι ≫ v))
  rwa [Subcomplex.lift_ι] at h

end DerivedGeometry.ClassicalPrestack

end
