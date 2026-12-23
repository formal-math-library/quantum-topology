import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.Existence
import Canon.Lemmas.InfinityCat.TensorPairingExistence.Uniqueness

/-!
# Exterior products are unique up to natural equivalence

An exterior product of `hB : B ⟶ T` and `hC : C ⟶ T` has coCartesian edges to its values from any
families `(v, hB b, hC c)`, as these are determined by their ends and their images in `T`.  So two
exterior products are naturally equivalent, and a map equivalent to one is one.

See more: Lurie, *Higher algebra*, Definition 4.5.1.3.

## Main results

* `InfinityCat.IsExternalTensorProduct.hasCoCartesianEdges`
* `InfinityCat.IsExternalTensorProduct.areNaturallyEquivalentOver`,
  `InfinityCat.IsExternalTensorProduct.of_areNaturallyEquivalentOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.IsExternalTensorProduct

variable {V B C T : SSet.{u}} {qB : B ⟶ NFin.{u}} {qC : C ⟶ NFin.{u}} {qT : T ⟶ NFin.{u}}
  {fB : V ⟶ B} {fC : V ⟶ C} {fT : V ⟶ T} {hB : B ⟶ T} {hC : C ⟶ T}
  {P P' : functorPairs qB qC fB fC ⟶ functorModule qT fT}
  (hP : IsExternalTensorProduct qB qC qT fB fC fT hB hC P)

include hP

/-- The target is a module over itself. -/
theorem isCommutativeModule :
    IsCommutativeModule qT (selfModule.toBase qT) (selfModule.toAlgebra qT) :=
  FurtherNotions.isCommutativeModule_selfModule hP.1.2.2.2

/-- The target is a module over the base. -/
theorem isCommutativeModule_functorModule :
    IsCommutativeModule (fT ≫ qT) (functorModule.toBase qT fT) (functorModule.toAlgebra qT fT) :=
  FurtherNotions.isCommutativeModule_restrictAlong hP.isCommutativeModule hP.1.1
    ⟨rfl, fun e he => by
      rw [← hP.fst_comp, NatTrans.comp_app_apply]
      exact hP.2.1.2.2.1.2 _ (hP.2.1.1.2 e he)⟩

/-- **An exterior product has coCartesian edges from all families to its values.** -/
theorem hasCoCartesianEdges {D : SSet.{u}} (m : D ⟶ functorPairs qB qC fB fC)
    {S N : D ⟶ selfModule qT}
    (hS : HasCoCartesianEdges (selfModule.toBase qT) (selfModule.toAlgebra qT) S N
      (m ≫ functorPairs.set qB qC fB fC ≫ NMarked.forgetPromotedArrow)
      (m ≫ functorPairs.fstEdge qB qC fB fC hB))
    (hN : N ≫ selfModule.arrow qT =
      m ≫ bilinearDomain.sndVar _ _ _ _ ≫ functorModule.arrow qC fC hC) :
    HasCoCartesianEdges (selfModule.toBase qT) (selfModule.toAlgebra qT) S
      (m ≫ P ≫ pullback.fst _ _)
      (m ≫ functorPairs.set qB qC fB fC ≫ NMarked.mergePromotedArrow)
      (m ≫ functorPairs.fstEdge qB qC fB fC hB) := by
  have h := hP.isCommutativeModule
  have : Quasicategory (NMarked.{u} (Fin 2)) := inferInstanceAs (Quasicategory (nerve _))
  have := h.isIsofibration.1
  have := h.isIsofibration.2.2.1
  obtain ⟨-, -, -, F, G, hG, hFG, hFP⟩ := hP
  have hFG' := hFG.precomp m
  obtain rfl : N = m ≫ G := pullback.hom_ext ((cancel_mono (coCartesianArrows qT).ι).1
    (by rw [Category.assoc, Category.assoc]; exact hN.trans ((congrArg (m ≫ ·) hG.symm).trans
      (Category.assoc _ _ _).symm))) (hS.comp_base.2.trans hFG'.comp_base.2.symm)
  rw [← Category.assoc] at hS hFG'
  exact (hFP.precomp m).of_areNaturallyEquivalentOver h
    (hS.areNaturallyEquivalentOver_start h NMarked.forgetPromotedArrow_ne_marked hFG'
      (AreNaturallyEquivalentOver.refl _ _))

/-- **Two exterior products are naturally equivalent**, over the marked sets and the base. -/
theorem areNaturallyEquivalentOver (hP' : IsExternalTensorProduct qB qC qT fB fC fT hB hC P') :
    AreNaturallyEquivalentOver hP.isCommutativeModule_functorModule.toAlgebraOver P P' := by
  have h := hP.isCommutativeModule
  have := h.isIsofibration.1
  have := h.isIsofibration.2.2.1
  refine .of_isPullback (FurtherNotions.isPullback_restrictAlong h rfl) (pullback.hom_ext ?_ ?_) ?_
  · simp only [Category.assoc, pullback.lift_fst]
    exact hP.comp_toAlgebra.trans hP'.comp_toAlgebra.symm
  · simp only [Category.assoc, pullback.lift_snd]
    exact hP.comp_toBase.trans hP'.comp_toBase.symm
  obtain ⟨-, -, -, F, G, hG, hFG, hFP⟩ := id hP
  refine hFP.areNaturallyEquivalentOver_end h ?_
    (AreNaturallyEquivalentOver.refl _ F)
  have := hP'.hasCoCartesianEdges (𝟙 _) (S := F) (N := G)
    (by rwa [Category.id_comp, Category.id_comp]) (by rwa [Category.id_comp])
  rwa [Category.id_comp, Category.id_comp, Category.id_comp] at this

/-- A map that is naturally equivalent to an exterior product is one. -/
theorem of_areNaturallyEquivalentOver
    (h : AreNaturallyEquivalentOver hP.isCommutativeModule_functorModule.toAlgebraOver P P') :
    IsExternalTensorProduct qB qC qT fB fC fT hB hC P' := by
  have hT := hP.isCommutativeModule
  have hM := hP.isCommutativeModule_functorModule
  obtain ⟨θ, hθ₀, hθ₁, hθ, hθi⟩ := h.exists_invertibleTransformation
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := hM.isCoCartesianFibration.1
  have := hM.isIsofibration.1
  have := hT.isIsofibration.2.2.1
  have hPP : P' ≫ hM.toAlgebraOver = P ≫ hM.toAlgebraOver := by
    rw [← hθ₁, Category.assoc, hθ, ι₁_fst_assoc]
  have hs := hPP =≫ pullback.snd _ _
  have hr := hPP =≫ pullback.fst _ _
  simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd] at hs hr
  refine ⟨hP.1, hP.2.1, ⟨hs.trans hP.comp_toBase, hr.trans hP.comp_toAlgebra, fun e he => ?_⟩, ?_⟩
  · rw [← hθ₁]
    exact isCoCartesianEdge_app_end hM.isCoCartesianFibration.1 θ e (hθ₀ ▸ hP.2.2.1.2.2 e he)
      fun k => isCoCartesianEdge_of_isInvertibleEdge hM.isCoCartesianFibration.1
        (Edge.mk' _) ((isInvertibleEdge_iff_edge _).1 (hθi k))
  obtain ⟨-, -, -, F, G, hG, hFG, hFP⟩ := id hP
  exact ⟨F, G, hG, hFG, hFP.of_areNaturallyEquivalentOver_end hT
    (h.comp_of_comm _ _ (FurtherNotions.isPullback_restrictAlong hT rfl).w)⟩

end InfinityCat.IsExternalTensorProduct
