/-
Ind-completions of braided tensor categories in finitely cocomplete categories.
-/
import Canon.Lemmas.CategoryTheory.IndDiagram.Cocontinuous
import Canon.Lemmas.CategoryTheory.IndDiagram.Monoidal
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.Cells

/-!
# Ind-completions of the objects of `Alg₂(Cat_k)`

* `HigherFusion.TensorCatC.ind`, `HigherFusion.BrTensorCatC.ind`: the ind-completion of a tensor
  category in finitely cocomplete categories is a tensor category in the presentable setting.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat IndDiagram

namespace HigherFusion

variable {k : Type u} [Field k]

/-- The tensor product of the ind-completion is cocontinuous and linear in each variable. -/
theorem isPrTensor_indDiagram {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [HasFiniteColimits C] [EssentiallySmall.{u} C]
    (h : IsRightExactBilinear k (curriedTensor C)) : IsPrTensor k (IndDiagram C) := by
  have h' : IsCocontinuousBilinear k (curriedTensor (IndDiagram C)) := isCocontinuousBilinear_map₂ h
  obtain ⟨h₁, h₂⟩ := h'
  have : MonoidalPreadditive (IndDiagram C) :=
    { whiskerLeft_zero := fun {X _ _} => have := (h₁ X).1; ((curriedTensor _).obj X).map_zero _ _
      zero_whiskerRight := fun {X _ _} =>
        have := (h₂ X).1; ((curriedTensor _).flip.obj X).map_zero _ _
      whiskerLeft_add := fun {X _ _} _ _ => (h₁ X).1.map_add
      add_whiskerRight := fun {X _ _} _ _ => (h₂ X).1.map_add }
  exact
    { locallyPresentable := inferInstance
      monoidalPreadditiveB := this
      monoidalLinear :=
        { whiskerLeft_smul := fun X _ _ r f => (h₁ X).2.1.map_smul f r
          smul_whiskerRight := fun r _ _ f X => (h₂ X).2.1.map_smul f r }
      preservesColimits_tensorLeft := fun x => (h₁ x).2.2
      preservesColimits_tensorRight := fun x => (h₂ x).2.2 }

/-- The ind-completion of a tensor category in finitely cocomplete categories. -/
noncomputable def TensorCatC.ind (C : TensorCatC k) : TensCat k where
  carrier := IndDiagram C.carrier
  isPrTensor := isPrTensor_indDiagram C.tensor_bilinear

/-- The ind-completion of a braided tensor category in finitely cocomplete categories. -/
noncomputable def BrTensorCatC.ind (A : BrTensorCatC k) : BrTensCat k where
  carrier := IndDiagram A.carrier
  isPrTensor := isPrTensor_indDiagram A.tensor_bilinear

end HigherFusion
