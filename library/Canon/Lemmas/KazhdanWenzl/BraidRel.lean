/-
The relation between the two copies of an endomorphism of `X ⊗ X` on the third tensor power.
-/
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The relation `P Q P - τ P = Q P Q - τ Q`

An endomorphism `e` of `X ⊗ X` in a linear monoidal category has two copies on `(X ⊗ X) ⊗ X`:
`P = e ▷ X` on the first two factors and `Q = α (X ◁ e) α⁻¹` on the last two.

* `KazhdanWenzl.BraidRel e τ`: the relation `P Q P - τ P = Q P Q - τ Q`. For an idempotent `e`
  and `τ = q / (1 + q) ^ 2` it says that `q - (1 + q) P` and `q - (1 + q) Q` satisfy the braid
  relation, so it is the relation of the Hecke algebra with parameter `q` on three strands.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe v u

/-- The relation `P Q P - τ P = Q P Q - τ Q` between the two copies `P = e ▷ X` and
`Q = α (X ◁ e) α⁻¹` on `(X ⊗ X) ⊗ X` of an endomorphism `e` of `X ⊗ X`. -/
def BraidRel {k : Type*} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] {X : C} (e : X ⊗ X ⟶ X ⊗ X) (τ : k) : Prop :=
  e ▷ X ≫ ((α_ X X X).hom ≫ X ◁ e ≫ (α_ X X X).inv) ≫ e ▷ X - τ • e ▷ X =
    ((α_ X X X).hom ≫ X ◁ e ≫ (α_ X X X).inv) ≫ e ▷ X ≫
      ((α_ X X X).hom ≫ X ◁ e ≫ (α_ X X X).inv) - τ • ((α_ X X X).hom ≫ X ◁ e ≫ (α_ X X X).inv)

end KazhdanWenzl
