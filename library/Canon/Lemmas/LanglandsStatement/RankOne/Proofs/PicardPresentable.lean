import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.ResolutionSlice
import Canon.Lemmas.LanglandsStatement.RankOne.PicardPoints.CurveCharts
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.DeRhamPresentable

/-!
# Crystals on the Picard stack of a curve are presentable

The line bundles on a curve over algebras form essentially small groupoids and, over reduced
algebras, descend to subalgebras of finite type, so sheaves on the de Rham prestack of the Picard
stack form a presentably symmetric monoidal infinity-category.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.1.

## Main results

* `LanglandsStatement.RankOne.exists_isPresentable_qcoh_picardPrestack_deRham`
* `LanglandsStatement.RankOne.isPresentablySymmetricMonoidal_qcoh_picardPrestack_deRham`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat DerivedGeometry AlgebraicGeometry ClassicalLanglands

noncomputable section

namespace LanglandsStatement.RankOne

variable {k : Type u} [Field k] [CharZero k]
  (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]

/-- **Sheaves on the de Rham prestack of the Picard stack of a curve form a presentable
infinity-category.** -/
theorem exists_isPresentable_qcoh_picardPrestack_deRham :
    ∃ h : Quasicategory (Prestack.QCoh (picardPrestack X).deRham : SSet.{u + 1}),
      @IsPresentable.{u} (Prestack.QCoh (picardPrestack X).deRham : SSet.{u + 1}) h :=
  (picardPrestack X).exists_isPresentable_qcoh_deRham
    (essentiallySmall_fiber_picardPrestack X)
    fun S _ hy => ReducedPoints.isContractible_conePoints_pointsProjection _
      (fun z hz => isFiltered_indexedOver_picardPrestack X z (hy := hz))
      (ReducedPoints.sliceTarget S) hy

/-- **Sheaves on the de Rham prestack of the Picard stack of a curve are presentably symmetric
monoidal.** -/
theorem isPresentablySymmetricMonoidal_qcoh_picardPrestack_deRham [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) :
    (Prestack.qcohMonoidal hq (picardPrestack X).deRham).IsPresentablySymmetricMonoidal.{u} :=
  (picardPrestack X).isPresentablySymmetricMonoidal_qcoh_deRham
    (essentiallySmall_fiber_picardPrestack X)
    (fun S _ hy => ReducedPoints.isContractible_conePoints_pointsProjection _
      (fun z hz => isFiltered_indexedOver_picardPrestack X z (hy := hz))
      (ReducedPoints.sliceTarget S) hy) hq

end LanglandsStatement.RankOne
