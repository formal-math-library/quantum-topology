import Canon.Bridge.Proofs.DerivedGeometry.SimplicialModules.PointPerfect
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.EquivalentFactor
import Canon.DerivedGeometry.IntegralTransforms.Proofs.RelativeTensor
import Canon.DerivedGeometry.IntegralTransforms.Proofs.RelativeTensor.CocontinuousActions
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductMaps
import Canon.Lemmas.FurtherTheory.DerivedGeometry.ProductOverPoint
import Canon.Lemmas.FurtherTheory.ExteriorProduct.Products
import Canon.Lemmas.FurtherTheory.ExternalProduct.SheafPullback

/-!
# Sheaves on a product of perfect stacks

Over a commutative ring, the quasi-coherent sheaves on a product of perfect stacks are the relative
tensor product of those on the factors, over the sheaves on the point.  This is the theorem for
fibre products by paths, transported to the product.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Theorem 4.7.

## Main results

* `FurtherTheorems.PerfectStacks.isStableRelativeTensor_product`
* `FurtherTheorems.PerfectStacks.isCocontinuouslyTensored_rightModule`: the right action.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k] {X X' : Prestack k}

/-- **Sheaves on a product are a tensor product**, among presentable stable infinity-categories. -/
theorem isStableRelativeTensor_product (hX : IsDerivedStack X.obj ∧ IsPerfectQC X)
    (hX' : IsDerivedStack X'.obj ∧ IsPerfectQC X') {P}
    (hP : IsExteriorProduct (associativeMonoidal (qcProj X)) (associativeMonoidal (qcProj X'))
      (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X'))))
      (qcMonoidalPullback (toPoint X)) (qcMonoidalPullback (toPoint X'))
      (qcMonoidalPullback (fibreProduct.fst (toPoint X) (toPoint X')))
      (qcMonoidalPullback (fibreProduct.snd (toPoint X) (toPoint X')))
      (associativeMonoidal (qcProj (point k))) P) :
    IsStableRelativeTensor.{u} (associativeMonoidal (qcProj (point k)))
      (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X))
        (qcMonoidalPullback (toPoint X)))
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X'))
        (qcMonoidalPullback (toPoint X'))) P := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hpt : IsDerivedStack (point k).obj ∧ IsPerfectQC (point k) :=
    ⟨point.isDerivedStack k, point.isPerfectQC k
      isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj⟩
  obtain ⟨⟨h₁, h₂⟩, ⟨P', hP'⟩, hall⟩ :=
    qc_fibreProduct_relativeTensor_proved hX hpt hX' (toPoint X) (toPoint X')
  have hR' := hall P' hP'
  have hD : ∀ Y : Prestack k, IsDeltaMonoidal 1 (associativeMonoidal (qcProj Y)) := fun Y =>
    have := isSymmetricMonoidal_qcProj hq Y
    isDeltaMonoidal_associativeMonoidal (qcProj Y)
  let v : pathReplacement (toPoint X') ⟶ X' := fibreProduct.snd (𝟙 _) (toPoint X')
  have he : InfinityCat.IsEquivalence (fibreMap (qcMonoidalPullback v)
      (isMonoidalFunctor_qcMonoidalPullback hq v).1 (NDelta.corolla 1)) := by
    have := FurtherTheory.quasicategory_qc X'
    have := FurtherTheory.quasicategory_qc (pathReplacement (toPoint X'))
    refine (FurtherTheory.isEquivalence_sheafPullback_incl (toPoint X')).of_comp_right ?_
    change InfinityCat.IsEquivalence (FurtherTheory.sheafPullback v ≫ _)
    rw [← FurtherTheory.sheafPullback_comp, pathReplacement.incl_snd,
      FurtherTheory.sheafPullback_id]
    exact isEquivalence_of_isIso _
  obtain ⟨P₀, hP₀, hR₀⟩ := IsExteriorProduct.exists_restriction (hD _) (hD _) (hD _) (hD _)
    (isMonoidalFunctor_qcMonoidalPullback hq v) (g := qcMonoidalPullback (toPoint X'))
    (by rw [← qcMonoidalPullback_comp]
        exact congrArg (qcMonoidalPullback (k := k)) (FurtherTheory.hom_ext_point _ _)) he
    (isMonoidalFunctor_qcMonoidalPullback hq _) hP' hR'
  rw [← qcMonoidalPullback_comp, fibreProduct.toPathReplacement_snd] at hP₀
  exact hR₀.of_areNaturallyEquivalent
    ((FurtherTheory.ExteriorProduct.isExteriorProduct_iff (hD _) hP₀).1 hP)

/-- Sheaves on `X` are cocontinuously tensored from the right over those on `Y` by pullback. -/
theorem isCocontinuouslyTensored_rightModule {Y : Prestack k} (f : X ⟶ Y) :
    FurtherTheory.IsCocontinuouslyTensored.{u} (reversedMonoidal (associativeMonoidal (qcProj Y)))
      (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f)) := by
  have key : ∀ S, S = selfTensored (reversedMonoidal (associativeMonoidal (qcProj X))) →
      FurtherTheory.IsCocontinuouslyTensored.{u}
        (reversedMonoidal (associativeMonoidal (qcProj Y)))
        (Limits.pullback.fst (qcMonoidalPullback f) (S.ι ≫ arrowEnd _ 1)) := by
    rintro _ rfl
    exact isCocontinuouslyTensored_right_qc f
  exact key _ (FurtherTheory.ModuleReversal.rightSelfTensored_eq_selfTensored _)

end FurtherTheorems.PerfectStacks
