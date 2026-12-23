import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.FurtherTheory.SheafColimits.Sheaves
import Canon.Lemmas.FurtherNotions.PerfectStacks.ModulesGenerated
import Canon.Lemmas.FurtherNotions.SelfModule.ChangeOfAlgebra
import Canon.Lemmas.FurtherNotions.SelfModule.RestrictPresentable

/-!
# Sheaves as a module in presentable infinity-categories over complexes

The tensor product of sheaves and their pullbacks preserve small colimits.  So sheaves on a
prestack on which they are presentable, for example an affine one, are a module in presentable
infinity-categories over the sheaves on the point.

## Main results

* `FurtherNotions.isPresentablySymmetricMonoidal_sheaves`
* `FurtherNotions.isPresentableCommutativeModule_sheafModule`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace FurtherNotions

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- The symmetric monoidal infinity-category of sheaves on a prestack. -/
noncomputable abbrev sheafTensor (Y : Prestack k) : SymmetricMonoidalInfinityCategory.{u + 1} :=
  ⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y⟩

/-- Presentable sheaves are presentably symmetric monoidal. -/
theorem isPresentablySymmetricMonoidal_sheaves [Quasicategory (QCoh Y : SSet.{u + 1})]
    (hY : InfinityCat.IsPresentable.{u} (QCoh Y : SSet.{u + 1})) :
    (sheafTensor Y).IsPresentablySymmetricMonoidal.{u} := by
  have : Quasicategory (underlying (sheafTensor Y).proj : SSet.{u + 1}) :=
    inferInstanceAs (Quasicategory (QCoh Y : SSet.{u + 1}))
  refine ⟨⟨inferInstance, hY⟩, fun T hT => ?_⟩
  refine FurtherTheory.SimplicialModules.preservesColimitsInEachVariable_of_isTensorFunctor
    (sheafTensor Y) hY.1 (fun i V G hG => (preservesSmallColimits_iff _).2 fun K hK => ?_) hT
  exact ((isCompatibleWithColimitsOfShape_id_iff K _).1
    (_root_.FurtherTheory.SheafColimits.isCompatibleWithColimitsOfShape_qcohProj hK Y)).2 2 i V G hG

/-- **Presentable sheaves are a module in presentable infinity-categories over complexes.** -/
theorem isPresentableCommutativeModule_sheafModule [Quasicategory (QCoh Y : SSet.{u + 1})]
    (hY : InfinityCat.IsPresentable.{u} (QCoh Y : SSet.{u + 1})) :
    IsPresentableCommutativeModule.{u} (qcohProj (point k))
      (functorModule.toBase (qcohProj Y) (pullback (toPoint Y)))
      (functorModule.toAlgebra (qcohProj Y) (pullback (toPoint Y))) :=
  have hq := isCoCartesianFamily_moduleFamilyProj k
  isPresentableCommutativeModule_functorModule (C := sheafTensor Y)
    (isPresentablySymmetricMonoidal_sheaves hY) (isSymmetricMonoidal_qcohProj hq _)
    (isSymMonFunctor_pullback hq _)
    (_root_.FurtherTheory.SheafColimits.preservesSmallColimits_underlyingPullback (toPoint Y))

/-- **Sheaves on every prestack form a stable infinity-category.** -/
theorem isStableCategory_sheaves (Y : Prestack k) :
    IsStableCategory (QCoh Y : SSet.{u + 1}) :=
  (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    (fun R => ⟨quasicategory_moduleCategory R,
      @IsCompactlyGenerated.isPresentable _ (quasicategory_moduleCategory R)
        (PerfectModules.compactlyGenerated_modTensorCategory R).1⟩)
    (fun R => PerfectModules.isStableCategory_moduleCategory R) (fun R S φ =>
      let ⟨F, F₁, G, hF, _, hF₁, _, h⟩ := exists_transport_restriction (R := R) (S := S) φ
      ⟨F, F₁, G, hF, hF₁, h⟩) Y).1

/-- **Presentable sheaves are a DG category.** -/
theorem isDGCategory_sheafModule [Quasicategory (QCoh Y : SSet.{u + 1})]
    (hY : InfinityCat.IsPresentable.{u} (QCoh Y : SSet.{u + 1})) :
    IsDGCategory k (functorModule.toBase (qcohProj Y) (pullback (toPoint Y)))
      (functorModule.toAlgebra (qcohProj Y) (pullback (toPoint Y)) ≫
        evaluation (point k) (groundPoint k)) := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hE : IsSymMonFunctor (qcohProj (point k)) (vectProj k)
      (evaluation (point k) (groundPoint k)) := isSymMonFunctor_evaluation hq _ (groundPoint k)
  have hT : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (evaluation (point k) (groundPoint k)) :=
    rlp_evaluation_of_isStronglyInitial hq.1 _
      ((isStronglyInitial_dgPoint_iff _ trivialFibrations_point _).1
        (isStronglyInitial_groundSemifree k))
  have h := isPresentableCommutativeModule_comp (isPresentableCommutativeModule_sheafModule hY)
    (isSymmetricMonoidal_modProj (groundSemifree k)) hE hT
  refine ⟨h, ?_⟩
  obtain ⟨hP, hQ, G, hFG, hGF⟩ := isEquivalence_functorModuleFamily_zero
    (isSymmetricMonoidal_qcohProj hq _) (isSymmetricMonoidal_qcohProj hq Y)
    (isSymMonFunctor_pullback hq (toPoint Y))
  exact isStableCategory_of_isEquivalence (F := G) ⟨hQ, hP, _, hGF.symm, hFG.symm⟩
    (isStableCategory_sheaves Y)

end FurtherNotions
