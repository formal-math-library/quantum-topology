import Mathlib.Algebra.Group.Nat.TypeTags
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.SingleObj

/-!
# A functor with two structures of a lax module functor

The natural numbers act trivially on the category with one object whose morphisms are the signs.
Every sign `e` gives a structure of a lax module functor on the identity functor of this category:
the structure morphism of the number `n` is `e ^ n`.

## Main results

* `CategoryTheory.Functor.LaxLeftLinear.exists_ne`: an identity functor with two structures.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace CategoryTheory.Functor.LaxLeftLinear

/-- The trivial action of the natural numbers on the category with one object whose morphisms are
the signs. -/
@[instance_reducible]
private def trivialAction : MonoidalLeftAction (Discrete (Multiplicative ℕ)) (SingleObj ℤˣ) where
  actionObj _ b := b
  actionHomLeft _ b := 𝟙 b
  actionHomRight _ _ _ f := f
  actionAssocIso _ _ b := Iso.refl b
  actionUnitIso b := Iso.refl b

attribute [local instance] trivialAction

/-- The structure on the identity functor in which the number `n` has the structure morphism
`e ^ n`. -/
@[instance_reducible]
private def powers (e : ℤˣ) : (𝟭 (SingleObj ℤˣ)).LaxLeftLinear (Discrete (Multiplicative ℕ)) where
  μₗ n _ := (e ^ n.as.toAdd : ℤˣ)
  μₗ_naturality_left := by
    rintro ⟨x⟩ ⟨y⟩ h b
    obtain rfl : x = y := Discrete.eq_of_hom h
    exact (mul_one (M := ℤˣ) _).trans (one_mul (M := ℤˣ) _).symm
  μₗ_naturality_right _ _ _ f := mul_comm (G := ℤˣ) _ f
  μₗ_associativity x y b := by
    change (1 : ℤˣ) * e ^ (x.as.toAdd + y.as.toAdd) = e ^ x.as.toAdd * e ^ y.as.toAdd * 1
    rw [one_mul, mul_one, pow_add]
  μₗ_unitality b := by
    change (1 : ℤˣ) = 1 * e ^ 0
    rw [pow_zero, one_mul]

/-- **Two structures.**  Some identity functor has two different structures of a lax module
functor. -/
theorem exists_ne :
    ∃ (C : Type) (_ : Category.{0} C) (_ : MonoidalCategory C) (M : Type) (_ : Category.{0} M)
      (_ : MonoidalLeftAction C M) (l l' : (𝟭 M).LaxLeftLinear C), l ≠ l' := by
  refine ⟨_, _, _, _, _, _, powers 1, powers (-1), fun h => ?_⟩
  have h1 : (1 ^ 1 : ℤˣ) = (-1) ^ 1 := congrArg (fun l => l.μₗ ⟨.ofAdd 1⟩ ()) h
  exact absurd h1 (by decide)

end CategoryTheory.Functor.LaxLeftLinear
