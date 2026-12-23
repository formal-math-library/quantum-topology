import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.QCohSmall.Proofs.FibreSmall
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.TwistedCohomologyDeRham

/-!
# The twisted cohomology over a field of characteristic zero

Over a field of characteristic zero the sheaves on the point are the complexes, a stable
presentable category, and pullback preserves small colimits.  So the twisted cohomology exists on
the de Rham prestack of a prestack in groupoids with essentially small groupoids of points and
contractible paths over the indices of reduced algebras.

## Main results

* `DerivedGeometry.Prestack.isPresentable_qcoh_point`: the sheaves on the point are presentable.
* `LanglandsStatement.exists_isTwistedCohomology_deRham_field`: the twisted cohomology.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- **The sheaves on the point are presentable.** -/
theorem isPresentable_qcoh_point (h : Quasicategory (QCoh (point k) : SSet.{u + 1})) :
    @IsPresentable.{u} (QCoh (point k) : SSet.{u + 1}) h := by
  obtain ⟨-, -, e, he, -⟩ := exists_isEquivalence_vect
    (isCoCartesianFibration_moduleFamilyProj k) (point k) trivialFibrations_point
  obtain ⟨hq, hp⟩ := exists_isPresentable_moduleCategory (groundSemifree k)
  exact he.isPresentable_iff.2 hp

end DerivedGeometry.Prestack

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- **The twisted cohomology exists** on the de Rham prestack of a prestack in groupoids with
essentially small groupoids of points and contractible paths over the indices of reduced
algebras, over a field of characteristic zero. -/
theorem exists_isTwistedCohomology_deRham_field {X : SSet.{u + 1}} (N : ClassicalPrestack k)
    (hN : ∀ R : CommAlgCat.{u} k, EssentiallySmall.{u} (N.p.Fiber R))
    (hpath : ∀ (S : (DGAlgebra k) _⦋0⦌) (y : (nerve N.obj : SSet.{u + 1}) _⦋0⦌),
      N.pointsProjection.app _ y = nerveEquiv.symm (ReducedPoints.sliceTarget S) →
        IsContractible (Eventual.conePoints N.pointsProjection
          (nerveCocone (ReducedPoints.indexForgetCocone (ReducedPoints.sliceTarget S))) y))
    (Q : X ⟶ Prestack.QCoh N.deRham)
    (x : (Prestack.QCoh N.deRham : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    ∃ c, IsTwistedCohomology Q x n c := by
  have := quasicategory_dgAlgebra k
  exact exists_isTwistedCohomology_deRham N hN hpath (isCoCartesianFamily_moduleFamilyProj k)
    (fun v => HasSmallFillers.of_iso (fibreIsoOfIsPullback isPullback_moduleOneProj v)
      (hasSmallFillers_fibre_moduleFamilyProj v))
    (Prestack.isStableCategory_qcoh _) Prestack.isPresentable_qcoh_point
    (Prestack.preservesSmallColimits_underlyingPullback_field _) Q x n

end LanglandsStatement

end
