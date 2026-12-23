import Canon.Published3.Garside.GarsideMonoid
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Monoid.TypeTags

/-!
# The natural numbers as a Garside monoid

* `Published.Garside.isGarsideMonoid_nat`: the natural numbers under addition are a Garside monoid.
* `Published.Garside.isGarsideElement_ofAdd`: its Garside elements are the positive numbers.
-/

namespace Published.Garside

open Multiplicative Published3

/-- Every positive number is a Garside element. -/
theorem isGarsideElement_ofAdd {k : ℕ} (hk : k ≠ 0) : IsGarsideElement (ofAdd k) := by
  refine ⟨fun a => exists_congr fun b => by rw [mul_comm], top_le_iff.1 fun x _ => ?_⟩
  have h : x = ofAdd 1 ^ toAdd x := by
    rw [← ofAdd_nsmul]
    simp
  have h1 : ofAdd 1 ∣ ofAdd k := ⟨ofAdd (k - 1), toAdd.injective (show k = 1 + (k - 1) by omega)⟩
  rw [h]
  exact Submonoid.pow_mem _ (Submonoid.subset_closure (by exact h1)) _

/-- The natural numbers under addition are a Garside monoid. -/
theorem isGarsideMonoid_nat : IsGarsideMonoid (Multiplicative ℕ) where
  atomic := ⟨toAdd, fun _ => toAdd_eq_zero, fun a b => (toAdd_mul a b).ge⟩
  fg := inferInstance
  cancel _ _ _ _ h := mul_left_cancel (mul_right_cancel h)
  left_lattice := ⟨inferInstance, fun _ _ => le_iff_exists_mul⟩
  right_lattice := ⟨inferInstance, fun _ _ => le_iff_exists_mul'⟩
  exists_isGarsideElement := ⟨_, isGarsideElement_ofAdd one_ne_zero⟩

end Published.Garside
