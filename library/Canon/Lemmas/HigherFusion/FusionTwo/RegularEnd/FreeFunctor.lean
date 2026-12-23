/-
Free module 2-functors.
-/
import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.HigherFusion.FusionTwo.LinearModule
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor.Unit

/-!
# Free module 2-functors

For an object `x` of a module 2-category `M` over `C`, `c ↦ c ▷ x` is a module 2-functor from the
regular module to `M`. It is linear when the action is, and its value at the unit is equivalent
to `x`.

* `HigherFusion.ModuleTwoCategory.freeFunctor`: the module 2-functor.
* `HigherFusion.ModuleTwoCategory.freeFunctor_isLinear`: linearity.
* `HigherFusion.ModuleTwoCategory.freeFunctor_obj_unit`: the value at the unit.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ModuleTwoCategory

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M) (x : M)

/-- The free module 2-functor `c ↦ c ▷ x` out of the regular module. -/
def freeFunctor : ModuleTwoFunctor (regular MC) A where
  toModuleTwoFunctorData := A.freeData x
  ω := A.freeω x
  ω_naturality := A.freeω_naturality x
  γ := A.freeγ x
  γ_naturality := A.freeγ_naturality x
  assoc_axiom := A.freeAssocAxiom x
  unit_axiom := A.freeUnitAxiom x

@[simp]
theorem freeFunctor_obj (c : C) : (A.freeFunctor x).obj c = A.actObj c x := rfl

/-- The value at the unit of the free module 2-functor at `x` is equivalent to `x`. -/
theorem freeFunctor_obj_unit :
    Bicategory.IsEquivalence
      (A.unitApp x : (A.freeFunctor x).obj MC.tensorUnit.unit ⟶ x) :=
  ⟨A.unit.inv.app x, ⟨Reduction.modAppIso A.unit.unit x⟩,
    ⟨Reduction.modAppIso A.unit.counit x⟩⟩

variable (k : Type w) [Field k] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear k (a ⟶ b)] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] [A.IsLinear k]

/-- A free module 2-functor into a linear module is linear. -/
theorem freeFunctor_isLinear : (A.freeFunctor x).toPseudofunctor.IsLinear k := by
  have h {c d : C} {f g : c ⟶ d} (η η' : f ⟶ g) (r : k) :
      A.actHom₂ (η + r • η') (𝟙 (𝟙 x)) =
        A.actHom₂ η (𝟙 (𝟙 x)) + r • A.actHom₂ η' (𝟙 (𝟙 x)) :=
    IsLinear.map₂_add_smul_left η η' _ r
  refine ⟨fun c d => ⟨fun {f g η η'} => ?_⟩, fun c d => ⟨fun {f g} η r => ?_⟩⟩
  · change A.actHom₂ (η + η') (𝟙 (𝟙 x)) = A.actHom₂ η (𝟙 (𝟙 x)) + A.actHom₂ η' (𝟙 (𝟙 x))
    simpa using h η η' 1
  · change A.actHom₂ (r • η) (𝟙 (𝟙 x)) = r • A.actHom₂ η (𝟙 (𝟙 x))
    have h₀ : A.actHom₂ (0 : f ⟶ g) (𝟙 (𝟙 x)) = 0 := by
      simpa using h (0 : f ⟶ g) 0 1
    simpa [h₀] using h 0 η r

end HigherFusion.ModuleTwoCategory
