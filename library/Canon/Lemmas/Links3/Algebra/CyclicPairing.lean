/-
Gauss sums of quadratic functions as finite sums, and the standard pairing of a cyclic group.
-/
import Canon.Algebra.QuadraticForm.GaussSum
import Mathlib.Data.ZMod.Basic

/-!
# Gauss sums and the standard pairing of a cyclic group

* `Published3.Links.CyclicPairing.gaussBrown_eq_sum`: the Gauss sum of a quadratic function, for
  rational representatives of its values.
* `Published3.Links.CyclicPairing.cyclicPairing n`: the pairing `xy / n` of the integers modulo `n`,
  with its values on the diagonal.
* `Published3.Links.CyclicPairing.sum_exp_four`: its Gauss sum for `n = 4`.
-/

noncomputable section

namespace Published3.Links.CyclicPairing

open Complex

/-- If the rational number `f y` represents `q y` for every `y`, the Gauss sum of the quadratic
function `q` is the sum of the numbers `exp (2πi f y)`. -/
theorem gaussBrown_eq_sum {G : Type*} [AddCommGroup G] [Fintype G] [Finite G]
    (q : QuadraticFunction G (AddCircle (1 : ℚ))) (f : G → ℚ) (hf : ∀ y, q y = f y) :
    q.gaussBrown = ∑ y, exp (2 * Real.pi * I * f y) := by
  rw [QuadraticFunction.gaussBrown, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hr : ∀ r : ℚ, (Rat.castHom ℝ).toAddMonoidHom r = (r : ℝ) := fun _ => rfl
  rw [hf, QuotientAddGroup.map_mk, hr, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- The homomorphism `x ↦ x / n` of the integers modulo `n` to `ℚ/ℤ`. -/
def cyclicHom (n : ℕ) : ZMod n →+ AddCircle (1 : ℚ) :=
  ZMod.lift n ⟨zmultiplesHom _ ((1 / n : ℚ) : AddCircle (1 : ℚ)), by
    rw [zmultiplesHom_apply, ← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_zmultiples_iff]
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [hn]⟩⟩

/-- The pairing `(x, y) ↦ xy / n` of the integers modulo `n`. -/
def cyclicPairing (n : ℕ) : ZMod n →+ ZMod n →+ AddCircle (1 : ℚ) :=
  AddMonoidHom.mul.compr₂ (cyclicHom n)

/-- The values of the pairing on the diagonal. -/
theorem cyclicPairing_self (n : ℕ) [NeZero n] (y : ZMod n) :
    cyclicPairing n y y = ((y.val ^ 2 / n : ℚ) : AddCircle (1 : ℚ)) := by
  have h : cyclicPairing n y y = cyclicHom n (((y.val ^ 2 : ℕ) : ℤ) : ZMod n) := by
    rw [Int.cast_natCast, Nat.cast_pow, ZMod.natCast_zmod_val, sq]
    rfl
  rw [h, cyclicHom, ZMod.lift_coe]
  change ((y.val ^ 2 : ℕ) : ℤ) • ((1 / n : ℚ) : AddCircle (1 : ℚ)) = _
  rw [← QuotientAddGroup.mk_zsmul]
  congr 1
  rw [zsmul_eq_mul]
  push_cast
  ring

/-- The sum of the numbers `exp (2πi y² / 4)` over the integers modulo `4`. -/
theorem sum_exp_four :
    ∑ y : ZMod 4, exp (2 * Real.pi * I * ((y.val ^ 2 / (4 : ℕ) : ℚ) : ℂ)) = 2 + 2 * I := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    ZMod.val_zero, h1, h2, h3]
  have e1 : 2 * (Real.pi : ℂ) * I * (((1 : ℕ) ^ 2 / (4 : ℕ) : ℚ) : ℂ) = Real.pi / 2 * I := by
    push_cast
    ring
  have e2 : 2 * (Real.pi : ℂ) * I * (((2 : ℕ) ^ 2 / (4 : ℕ) : ℚ) : ℂ) = 2 * Real.pi * I := by
    push_cast
    ring
  have e3 : 2 * (Real.pi : ℂ) * I * (((3 : ℕ) ^ 2 / (4 : ℕ) : ℚ) : ℂ) =
      Real.pi / 2 * I + 2 * Real.pi * I + 2 * Real.pi * I := by
    push_cast
    ring
  rw [e1, e2, e3, exp_add, exp_add, exp_two_pi_mul_I, exp_pi_div_two_mul_I]
  simp
  ring

end Published3.Links.CyclicPairing

end
