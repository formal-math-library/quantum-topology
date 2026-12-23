/-
Semisimple completions of linear 2-categories.
-/
import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory

/-!
# Semisimple completions

The semisimple completion of a linear 2-category first adds finite sums and retracts of
1-morphisms, then finite sums of objects and the objects that split separable monads.  Up to
equivalence a functor into a semisimple 2-category is the inclusion into this completion when it is
bijective on 2-morphisms and its values generate the target under these operations.

* `HigherFusion.IsSemisimpleCompletion`: the definition.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace HigherFusion

/-- A functor `F` from a linear 2-category, which may lack sums and retracts, to a linear
2-category `D` *is a semisimple completion* when `D` is finite semisimple, `F` is linear and
bijective on 2-morphisms, every 1-morphism between two values of `F` is a retract of a finite sum of
values of `F`, and the identity of every object `x` of `D` is a retract of a finite sum of
1-morphisms `x ⟶ F a ⟶ x`. -/
structure IsSemisimpleCompletion {B : Type u₁} [Bicategory.{w₁, v₁} B]
    [∀ a b : B, Preadditive (a ⟶ b)] {D : Type u₂} [Bicategory.{w₂, v₂} D]
    [∀ a b : D, Preadditive (a ⟶ b)] (k : Type w) [Field k] [∀ a b : B, Linear k (a ⟶ b)]
    [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D] (F : B ⥤ᵖ D) : Prop where
  /-- The target is finite semisimple. -/
  isFiniteSemisimpleTwoCategory : IsFiniteSemisimpleTwoCategory D k
  /-- The functor is linear on 2-morphisms. -/
  locallyLinear : F.LocallyLinear k
  /-- The functor is bijective on 2-morphisms. -/
  bijective_map₂ {a b : B} (f g : a ⟶ b) :
    Function.Bijective (F.map₂ : (f ⟶ g) → (F.map f ⟶ F.map g))
  /-- The 1-morphisms between two values are retracts of finite sums of values. -/
  exists_retract {a b : B} (f : F.obj a ⟶ F.obj b) :
    ∃ (n : ℕ) (g : Fin n → (a ⟶ b)) (s : ∀ i, f ⟶ F.map (g i)) (r : ∀ i, F.map (g i) ⟶ f),
      ∑ i, s i ≫ r i = 𝟙 f
  /-- The identities are retracts of finite sums of 1-morphisms through values. -/
  exists_condensate (x : D) :
    ∃ (n : ℕ) (a : Fin n → B) (f : ∀ i, x ⟶ F.obj (a i)) (g : ∀ i, F.obj (a i) ⟶ x)
      (s : ∀ i, 𝟙 x ⟶ f i ≫ g i) (r : ∀ i, f i ≫ g i ⟶ 𝟙 x), ∑ i, s i ≫ r i = 𝟙 (𝟙 x)

end HigherFusion
