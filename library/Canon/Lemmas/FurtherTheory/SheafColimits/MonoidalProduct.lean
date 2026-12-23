import Canon.Lemmas.DerivedGeometry.IntegralTransform.MonoidalPullback
import Canon.Lemmas.DerivedGeometry.PerfectStacks.HomotopyCriterion
import Canon.Lemmas.FurtherTheory.DerivedGeometry.SimplicialModules.TensorColimits
import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionColimits
import Canon.Lemmas.FurtherTheory.SheafColimits.Sheaves
import Canon.Lemmas.FoundationalLemmas.MonoidalTensorUnique
import Canon.Lemmas.InfinityCat.MonoidalProductOfSymmetric
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackFree

/-!
# The monoidal infinity-category of sheaves is compatible with small colimits

The underlying monoidal infinity-category of the sheaves on a prestack is cocomplete, its product
preserves small colimits in each variable, and monoidal pullback preserves them.

## Main results

* `FurtherTheory.SheafColimits.preservesColimitsInEachVariable_of_isMonoidalProduct`.
* `FurtherTheory.SheafColimits.preservesSmallColimits_monoidalPullback`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace FurtherTheory.SheafColimits

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Sheaves on a prestack are cocomplete.** -/
theorem isCocomplete_qcoh (Y : Prestack k) : SSet.IsCocomplete.{u} (QCoh Y : SSet.{u + 1}) := by
  have := quasicategory_dgAlgebra k
  have := (isSymmetricMonoidal_qcohProj
    (isCoCartesianFamily_moduleFamilyProj k) Y).isCoCartesianFibration.1
  have : Quasicategory (QCoh Y : SSet.{u + 1}) := quasicategory_fibre (qcohProj Y) (NFin.pt 1)
  exact isCocomplete_of_hasColimitsOfShape fun K hK => (hasColimitsOfShape_qcoh_and_detects hK Y).1

/-- **Monoidal products of sheaves preserve small colimits in each variable.** -/
theorem preservesColimitsInEachVariable_of_isMonoidalProduct {Y : Prestack k}
    {T : (deltaUnderlying 1 (associativeMonoidal (qcohProj Y)) : SSet.{u + 1}) ⊗
      (deltaUnderlying 1 (associativeMonoidal (qcohProj Y)) : SSet.{u + 1}) ⟶
        (deltaUnderlying 1 (associativeMonoidal (qcohProj Y)) : SSet.{u + 1})}
    (hT : IsMonoidalProduct (associativeMonoidal (qcohProj Y)) T) :
    PreservesColimitsInEachVariable.{u} T := by
  have := quasicategory_dgAlgebra k
  let C := PerfectStacks.qcohTensorCategory Y
    (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y)
  have := C.isSymmetricMonoidal
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (underlying C.proj : SSet.{u + 1}) := quasicategory_fibre _ _
  obtain ⟨T₀, hT₀⟩ := InfinityCat.Operators.exists_tensorProduct C
  have h₀ : PreservesColimitsInEachVariable.{u} T₀ :=
    SimplicialModules.preservesColimitsInEachVariable_of_isTensorFunctor C (isCocomplete_qcoh Y)
      (fun i V G hG => (preservesSmallColimits_iff _).2 fun K hK =>
        ((isCompatibleWithColimitsOfShape_id_iff K C.proj).1
          (isCompatibleWithColimitsOfShape_qcohProj hK Y)).2 2 i V G hG) hT₀
  have := (isDeltaMonoidal_associativeMonoidal C.proj).isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  have := isIso_associativeUnderlying C.proj
  have hS := isEquivalence_of_isIso (associativeUnderlying C.proj)
  have e := (FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_of_isMonoidalProduct hT
    hT₀.isMonoidalProduct).comp_right (associativeUnderlying C.proj)
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at e
  exact ModuleAlong.preservesColimitsInEachVariable_of_comp hS hS.preservesSmallColimits
    hS.preservesSmallColimits h₀ e

/-- **Monoidal pullback of sheaves preserves small colimits.** -/
theorem preservesSmallColimits_monoidalPullback {X Y : Prestack k} (f : X ⟶ Y) :
    PreservesSmallColimits.{u}
      (fibreMap (monoidalPullback f) (monoidalPullback_proj f) (NDelta.corolla.{u + 1} 1)) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := isSymmetricMonoidal_qcohProj hq X
  have := isSymmetricMonoidal_qcohProj hq Y
  have := (isDeltaMonoidal_associativeMonoidal (qcohProj X)).isCoCartesianFibration.1
  have := (isDeltaMonoidal_associativeMonoidal (qcohProj Y)).isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal (qcohProj X)) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal (qcohProj Y)) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  have := isIso_associativeUnderlying (qcohProj X)
  have := isIso_associativeUnderlying (qcohProj Y)
  have e : fibreMap (monoidalPullback f) (monoidalPullback_proj f) (NDelta.corolla.{u + 1} 1) ≫
      associativeUnderlying (qcohProj X) = associativeUnderlying (qcohProj Y) ≫
        underlyingPullback f := by
    refine (cancel_mono (QCoh X).ι).1 ?_
    simp only [associativeUnderlying, underlyingPullback, fibreMap, Category.assoc,
      Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
    rw [monoidalPullback_fst]
  refine ModuleAlong.preservesSmallColimits_of_comp
    (isEquivalence_of_isIso (associativeUnderlying (qcohProj X))) (e ▸ ?_)
  exact PresentableObj.preservesSmallColimits_comp
    (isEquivalence_of_isIso (associativeUnderlying (qcohProj Y))).preservesSmallColimits
    (preservesSmallColimits_underlyingPullback f)

end FurtherTheory.SheafColimits
