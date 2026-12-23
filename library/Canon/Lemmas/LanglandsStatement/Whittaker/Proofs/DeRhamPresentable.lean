import Canon.Bridge.Proofs.DerivedGeometry.QCohDescentPresentable
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.TwistedCohomologyDeRham

/-!
# Presentable categories of sheaves on de Rham prestacks

Sheaves on the de Rham prestack of a prestack in groupoids descend to a small diagram of points,
so they form a presentable stable symmetric monoidal infinity-category.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.1.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_isPresentable_qcoh_deRham`
* `DerivedGeometry.ClassicalPrestack.isPresentablySymmetricMonoidal_qcoh_deRham`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] [CharZero k] (N : ClassicalPrestack k)
  (hN : ∀ R : CommAlgCat.{u} k, EssentiallySmall.{u} (N.p.Fiber R))
  (hpath : ∀ (S : (DGAlgebra k) _⦋0⦌) (y : (nerve N.obj : SSet.{u + 1}) _⦋0⦌),
    N.pointsProjection.app _ y = nerveEquiv.symm (ReducedPoints.sliceTarget S) →
      IsContractible (Eventual.conePoints N.pointsProjection
        (nerveCocone (ReducedPoints.indexForgetCocone (ReducedPoints.sliceTarget S))) y))

include hN hpath

/-- **Sheaves on a de Rham prestack form a presentable infinity-category.** -/
theorem exists_isPresentable_qcoh_deRham :
    ∃ h : Quasicategory (Prestack.QCoh N.deRham : SSet.{u + 1}),
      @IsPresentable.{u} (Prestack.QCoh N.deRham : SSet.{u + 1}) h := by
  obtain ⟨C, _, hC, s, hs⟩ := N.exists_small_descends_deRham hN hpath
    ((isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj)
  exact Prestack.exists_isPresentable_qcoh_of_descends hC s hs

/-- **Sheaves on a de Rham prestack are presentably symmetric monoidal.** -/
theorem isPresentablySymmetricMonoidal_qcoh_deRham [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) :
    (Prestack.qcohMonoidal hq N.deRham).IsPresentablySymmetricMonoidal.{u} := by
  obtain ⟨C, _, hC, s, hs⟩ := N.exists_small_descends_deRham hN hpath
    ((isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj)
  exact Prestack.isPresentablySymmetricMonoidal_qcoh_of_descends hC s hs hq

end DerivedGeometry.ClassicalPrestack
