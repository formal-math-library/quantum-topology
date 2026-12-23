import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Field.Defs

/-!
# Products of powers of one element

In a field the product of integral powers of one non-zero element is the power of the sum.

## Main statement

* `GarsideBaxter.DonaldsonThomas.prod_zpow_eq`.
-/

namespace GarsideBaxter.DonaldsonThomas

/-- A product of powers of one element is the power of the sum. -/
theorem prod_zpow_eq {F : Type*} [Field F] {x : F} (hx : x ≠ 0) {α : Type*} (s : Finset α)
    (f : α → ℤ) : ∏ i ∈ s, x ^ f i = x ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]

end GarsideBaxter.DonaldsonThomas
