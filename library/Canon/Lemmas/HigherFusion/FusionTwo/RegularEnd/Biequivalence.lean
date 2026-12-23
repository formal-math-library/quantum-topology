/-
Linear module endofunctors of a regular module.
-/
import Canon.Lemmas.Bicategory.Whitehead
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.Evaluation
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor

/-!
# The endofunctors of the regular module form the monoidal 2-category

Evaluation at the unit is a biequivalence from the linear module endofunctors of the regular
module of `C` to `C`: every object is the value at the unit of the free module 2-functor on it,
every 1-morphism between values at the unit extends to a module transformation, and evaluation is
fully faithful on 2-morphisms.

* `HigherFusion.LinearModuleEnd.evaluation_isEquivalence`: the biequivalence.
-/

universe w w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.LinearModuleEnd

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C} (k : Type w) [Field k]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
  [(ModuleTwoCategory.regular MC).IsLinear k]

/-- Every object is the value at the unit of a linear module endofunctor. -/
theorem exists_evalUnit_equivalent (c : C) :
    ∃ F : LinearModuleEnd k (ModuleTwoCategory.regular MC),
      Bicategory.Equivalent C (F.1.obj MC.tensorUnit.unit) c :=
  ⟨⟨(ModuleTwoCategory.regular MC).freeFunctor c,
      (ModuleTwoCategory.regular MC).freeFunctor_isLinear c k⟩,
    _, (ModuleTwoCategory.regular MC).freeFunctor_obj_unit c⟩

/-- **Evaluation at the unit is a biequivalence**: `End_C(C)` is equivalent to `C`. -/
theorem evaluation_isEquivalence :
    (evaluation k (ModuleTwoCategory.regular MC) MC.tensorUnit.unit).IsEquivalence := by
  refine Pseudofunctor.isEquivalence_of_essSurj_of_mapFunctor _
    (exists_evalUnit_equivalent k) fun F G => ?_
  obtain ⟨_, _⟩ := evaluation_mapFunctor_fullyFaithful k F G
  have : ((evaluation k (ModuleTwoCategory.regular MC) MC.tensorUnit.unit).mapFunctor F
      G).EssSurj :=
    ⟨fun g => let ⟨θ, h⟩ := ModuleTwoFunctor.exists_app_unit_iso g
      ⟨InducedBicategory.mkHom θ, h⟩⟩
  exact { }

end HigherFusion.LinearModuleEnd
