/-
The Fox derivatives of a commutator of two generators.
-/
import Canon.Lemmas.Alexander.FoxCalculus

/-!
# The Fox derivatives of a commutator

## Main result

* `Alexander.foxRow_commutator`: the derivatives of `⁅x, y⁆` are `1 - x y x⁻¹` and `x - ⁅x, y⁆`.
-/

open scoped commutatorElement

namespace Alexander

variable {α : Type*} [DecidableEq α] {H : Type*} [Group H]

/-- The free differential of the commutator of two generators. -/
theorem foxRow_commutator (f : FreeGroup α →* H) (x y : α) :
    foxRow f ⁅FreeGroup.of x, FreeGroup.of y⁆ =
      Pi.single x (1 - MonoidAlgebra.of ℤ H (f (FreeGroup.of x) * f (FreeGroup.of y) *
        (f (FreeGroup.of x))⁻¹)) +
      Pi.single y (MonoidAlgebra.of ℤ H (f (FreeGroup.of x)) -
        MonoidAlgebra.of ℤ H ⁅f (FreeGroup.of x), f (FreeGroup.of y)⁆) := by
  rw [commutatorElement_def, foxRow_mul, foxRow_mul, foxRow_mul, foxRow_inv, foxRow_inv, foxRow_of,
    foxRow_of, commutatorElement_def]
  simp only [map_inv, smul_neg, smul_smul, ← map_mul (MonoidAlgebra.of ℤ H), map_mul f]
  rw [sub_eq_add_neg, sub_eq_add_neg, Pi.single_add, Pi.single_add, Pi.single_neg, Pi.single_neg]
  simp only [← Pi.single_smul, smul_eq_mul, mul_one]
  abel

end Alexander
