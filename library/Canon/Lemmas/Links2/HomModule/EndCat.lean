/-
The linear monoidal category of 1-endomorphisms.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.Lemmas.CategoryTheory.Monoidal.OppositeLinear
import Canon.TensorCat.LinearMonoidalCat
import Mathlib.CategoryTheory.Bicategory.End

/-!
# The linear monoidal category of 1-endomorphisms

The 1-endomorphisms of an object of a linear 2-category form a linear monoidal category under
composition. Mathlib's monoidal category `EndMonoidal a` has `f ⊗ g = f ≫ g`; here the order is that
of the composition of functors.

## Main definitions

* `Published2.HomModule.endCat k a`: the linear monoidal category `Hom(a, a)`.
-/

namespace Published2.HomModule

open CategoryTheory Bicategory

universe w w' v u

variable (k : Type w) [Field k] {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

include k in
/-- The composition of 1-endomorphisms is additive in each variable. -/
theorem monoidalPreadditive (a : B) : MonoidalPreadditive (EndMonoidal a) where
  whiskerLeft_add {f _ _} η θ := LocallyLinear.whiskerLeft_add k f η θ
  add_whiskerRight {f _ _} η θ := LocallyLinear.add_whiskerRight k η θ f
  whiskerLeft_zero {f g h} := by
    simpa using LocallyLinear.whiskerLeft_smul f (0 : k) (0 : g ⟶ h)
  zero_whiskerRight {f g h} := by
    simpa using LocallyLinear.smul_whiskerRight (0 : k) (0 : g ⟶ h) f

/-- The linear monoidal category `Hom(a, a)` of 1-endomorphisms of an object `a` of a linear
2-category, with `f ⊗ g = f ∘ g`. -/
def endCat (a : B) : LinearMonoidalCat.{w, w', v} k :=
  letI : MonoidalPreadditive (EndMonoidal a) := monoidalPreadditive k a
  letI : MonoidalLinear k (EndMonoidal a) :=
    { whiskerLeft_smul := fun f _ _ r η => LocallyLinear.whiskerLeft_smul f r η
      smul_whiskerRight := fun r _ _ η f => LocallyLinear.smul_whiskerRight r η f }
  { carrier := (EndMonoidal a)ᴹᵒᵖ
    preadditive := Preadditive.monoidalOpposite
    linear := Linear.monoidalOpposite k
    monoidalPreadditiveB := MonoidalPreadditive.monoidalOpposite
    monoidalLinear := MonoidalLinear.monoidalOpposite k }

end Published2.HomModule
