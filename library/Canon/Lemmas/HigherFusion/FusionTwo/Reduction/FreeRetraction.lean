/-
Free retractions of module 2-categories.
-/
import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.HigherFusion.FusionTwo.ModuleBicategory
import Canon.HigherFusion.FusionTwo.ModuleComposite

/-!
# Free retractions

A free retraction of a module 2-category `M` over `C` exhibits the identity of `M` as a retract of
a composite `M → C → M` of linear module 2-functors through the regular module.

* `HigherFusion.Reduction.FreeRetraction`: the data.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

namespace HigherFusion.Reduction

variable (k : Type w) [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)]

/-- Linear module 2-functors `forget : M → C` and `free : C → M` with the identity of `M` a
retract of their composite, up to a retract of 1-morphisms. -/
structure FreeRetraction (A : ModuleTwoCategory MC M) where
  /-- The module 2-functor to the regular module. -/
  forget : ModuleTwoFunctor A (ModuleTwoCategory.regular MC)
  /-- The module 2-functor from the regular module. -/
  free : ModuleTwoFunctor (ModuleTwoCategory.regular MC) A
  /-- `forget` is linear. -/
  forget_isLinear : forget.toPseudofunctor.IsLinear k
  /-- `free` is linear. -/
  free_isLinear : free.toPseudofunctor.IsLinear k
  /-- The module transformation into the composite. -/
  sect : ModuleTwoFunctor.id A ⟶ forget.comp free
  /-- The module transformation back. -/
  retr : forget.comp free ⟶ ModuleTwoFunctor.id A
  /-- The module modification `𝟙 ⟶ sect ≫ retr`. -/
  incl : 𝟙 (ModuleTwoFunctor.id A) ⟶ sect ≫ retr
  /-- The module modification back. -/
  proj : sect ≫ retr ⟶ 𝟙 (ModuleTwoFunctor.id A)
  /-- `proj` splits `incl`. -/
  incl_proj : incl ≫ proj = 𝟙 _

end HigherFusion.Reduction
