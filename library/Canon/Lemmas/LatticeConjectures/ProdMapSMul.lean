/-
Products of scalar multiples in a monoid with a compatible action.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Action.Defs

/-!
# Products of scalar multiples

Mathlib's `List.smul_prod` is for one scalar; here each factor has its own.

## Main results

* `LatticeConjectures.prod_map_smul`: the scalars of a product of scalar multiples come out.
-/

namespace LatticeConjectures

/-- A product of scalar multiples is the product of the scalars times the product. -/
theorem prod_map_smul {A R k : Type*} [CommMonoid k] [Monoid R] [MulAction k R]
    [IsScalarTower k R R] [SMulCommClass k R R] (a : A → k) (f : A → R) :
    ∀ l : List A, (l.map fun x => a x • f x).prod = (l.map a).prod • (l.map f).prod
  | [] => by simp
  | x :: l => by
    simp only [List.map_cons, List.prod_cons, prod_map_smul a f l]
    exact smul_mul_smul_comm ..

end LatticeConjectures
