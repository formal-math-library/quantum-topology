/-
Evaluation of linear module endofunctors at an object.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Module.RegularEndCells

/-!
# Evaluation of module endofunctors

Evaluation at an object is a pseudofunctor from linear module endofunctors to the module.  On
the regular module, evaluation at the unit is fully faithful on 2-morphisms.

* `HigherFusion.LinearModuleEnd.evaluation`: the pseudofunctor.
* `HigherFusion.LinearModuleEnd.evaluation_mapFunctor_fullyFaithful`: full faithfulness at the
  unit.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.LinearModuleEnd

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C} (k : Type w) [Field k]

section

variable {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M) (m : M)

/-- Evaluation of module endofunctors, transformations and modifications at an object. -/
noncomputable def evaluation : LinearModuleEnd k A ⥤ᵖ M where
  obj F := F.1.obj m
  map θ := θ.hom.trans.app m
  map₂ Γ := Γ.hom.1.as.app m
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_whisker_right _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_associator _ _ _ := by
    erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.id_comp,
      Category.comp_id]
    rfl
  map₂_left_unitor _ := by
    erw [id_whiskerRight, Category.id_comp, Category.id_comp]
    rfl
  map₂_right_unitor _ := by
    erw [whiskerLeft_id, Category.id_comp, Category.id_comp]
    rfl

end

section Regular

variable [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
  (F G : LinearModuleEnd k (ModuleTwoCategory.regular MC))

/-- Evaluation at the unit of the regular module is fully faithful on 2-morphisms. -/
theorem evaluation_mapFunctor_fullyFaithful :
    ((evaluation k (ModuleTwoCategory.regular MC) MC.tensorUnit.unit).mapFunctor F G).Full ∧
      ((evaluation k (ModuleTwoCategory.regular MC) MC.tensorUnit.unit).mapFunctor F G).Faithful :=
  ⟨⟨fun y => (evalUnit_bijective _ _).2 y⟩, ⟨fun h => (evalUnit_bijective _ _).1 h⟩⟩

end Regular

end HigherFusion.LinearModuleEnd
