import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.DerivedGeometry.ModuleTensorColimits
import Canon.Lemmas.DerivedGeometry.QCohSmall.Proofs.FibreSmall
import Canon.Lemmas.DerivedGeometry.QCohTensorColimits
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.TwistedCohomologyField
import Canon.Lemmas.LanglandsStatement.Whittaker.Untwist

/-!
# Untwisting over a field of characteristic zero

Over a field of characteristic zero the tensor product of sheaves on the point preserves small
colimits in each variable, and pullback from the point to a de Rham prestack with small groupoids
of points has a right adjoint.  So cohomology twisted by an invertible sheaf is right adjoint to
tensoring pullbacks with the shifted inverse.

## Main results

* `DerivedGeometry.Prestack.isCompatibleWithColimitsOfShape_qcohProj_field`: the tensor product.
* `LanglandsStatement.IsTwistedCohomology.exists_untwist_deRham_field`: the untwisting.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

variable {k : Type u} [Field k] [CharZero k]

namespace DerivedGeometry.Prestack

/-- The tensor product of sheaves preserves small colimits in each variable. -/
theorem isCompatibleWithColimitsOfShape_qcohProj_field (Y : Prestack k) (K : SSet.{u + 1})
    (hK : ∀ m, Small.{u} (K.obj m)) :
    IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) (qcohProj Y) :=
  have := quasicategory_dgAlgebra k
  have := (isStableCategory_qcoh Y).quasicategory
  have h := qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange Y
  isCompatibleWithColimitsOfShape_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y K
    (fun R => isCompatibleWithColimitsOfShape_modProj R K hK)
    (fun R => isSymmetricMonoidal_modProj R) (hasColimitsOfShape_of_isCocomplete h.2.1 hK)
    (h.2.2 K hK)

end DerivedGeometry.Prestack

namespace LanglandsStatement

open DerivedGeometry

/-- **The untwisting** on the de Rham prestack of a prestack in groupoids with essentially small
groupoids of points and contractible paths over the indices of reduced algebras. -/
theorem IsTwistedCohomology.exists_untwist_deRham_field {N : ClassicalPrestack k}
    (hN : ∀ R : CommAlgCat.{u} k, EssentiallySmall.{u} (N.p.Fiber R))
    (hpath : ∀ (S : (DGAlgebra k) _⦋0⦌) (y : (nerve N.obj : SSet.{u + 1}) _⦋0⦌),
      N.pointsProjection.app _ y = nerveEquiv.symm (ReducedPoints.sliceTarget S) →
        IsContractible (Eventual.conePoints N.pointsProjection
          (nerveCocone (ReducedPoints.indexForgetCocone (ReducedPoints.sliceTarget S))) y))
    {X : SSet.{u + 1}} {Q : X ⟶ Prestack.QCoh N.deRham}
    {x x' : (Prestack.QCoh N.deRham : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    (hx : IsTensorWith x' (SSet.const x : Δ[0] ⟶ Prestack.QCoh N.deRham)
      (SSet.const (Prestack.structureSheaf N.deRham)))
    {c : X ⟶ Prestack.QCoh (Prestack.point k)} (hc : IsTwistedCohomology Q x n c) :
    ∃ (w : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌)
      (y : (Prestack.QCoh N.deRham : SSet.{u + 1}) _⦋0⦌)
      (Ψ : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ Prestack.QCoh N.deRham),
      IsShift (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) (-n)
          (Prestack.structureSheaf (Prestack.point k)) w ∧
        IsTensorWith x'
          (SSet.const ((Prestack.underlyingPullback (Prestack.toPoint N.deRham)).app _ w) :
            Δ[0] ⟶ Prestack.QCoh N.deRham) (SSet.const y) ∧
        IsTensorWith y (Prestack.underlyingPullback (Prestack.toPoint N.deRham)) Ψ ∧
        IsRightAdjointOn Ψ Q c := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFamily_moduleFamilyProj k
  have hpt := Prestack.isStableCategory_qcoh (Prestack.point k)
  have := hpt.quasicategory
  have := (Prestack.isStableCategory_qcoh N.deRham).quasicategory
  obtain ⟨C, _, hC, s, hs⟩ := N.exists_small_descends_deRham hN hpath
    (hM.1.of_isPullback isPullback_moduleOneProj)
  have hsmall := Prestack.hasSmallFillers_qcoh_of_descends hM.1
    (fun v => HasSmallFillers.of_iso (fibreIsoOfIsPullback isPullback_moduleOneProj v)
      (hasSmallFillers_fibre_moduleFamilyProj v)) N.deRham hC s hs
  exact IsTwistedCohomology.exists_untwist hM hpt
    (Prestack.isCompatibleWithColimitsOfShape_qcohProj_field _)
    (fun d => exists_isStronglyFinal_overObjects (Prestack.isPresentable_qcoh_point inferInstance)
      hsmall _ ((preservesSmallColimits_iff _).1
        (Prestack.preservesSmallColimits_underlyingPullback_field _)) d) hx hc

end LanglandsStatement

end
