/-
Quadratic forms made of even powers, on signed measures with vanishing lower moments.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Even powers and signed measures with vanishing moments

Let finitely many points `ω` have weights `w ω`, of either sign, values `a ω` and classes `r ω`,
and let `κ` be any function of two classes.  If over every class the moments of the values of
order less than `d` vanish, then the double sum of `w ω w ω' (a ω + a ω' + κ (r ω) (r ω')) ^ (2d)`
is `(2d choose d)` times the square of the moment of order `d`.  So it is non-negative, whatever
`κ` is.

## Main results

* `UniversalPairing.sum_sum_mul_pow_eq`: the double sum.
-/

namespace UniversalPairing

open Finset

variable {Ω T : Type*} {s : Finset Ω} {w a : Ω → ℝ} {d : ℕ}

/-- If the moments of order less than `d` vanish, then so do those of the values shifted by a
constant. -/
theorem sum_mul_add_pow_eq_zero (h : ∀ i < d, ∑ ω ∈ s, w ω * a ω ^ i = 0) (c : ℝ) {e : ℕ}
    (he : e < d) : ∑ ω ∈ s, w ω * (a ω + c) ^ e = 0 := by
  simp only [add_pow, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  calc ∑ ω ∈ s, w ω * (a ω ^ i * c ^ (e - i) * (e.choose i)) =
        (∑ ω ∈ s, w ω * a ω ^ i) * (c ^ (e - i) * e.choose i) := by
        rw [sum_mul]
        exact sum_congr rfl fun ω _ => by ring
    _ = 0 := by rw [h i (lt_of_le_of_lt (Nat.lt_succ_iff.1 (mem_range.1 hi)) he), zero_mul]

/-- If the moments of order less than `d` vanish, then the moment of order `d` does not change
when the values are shifted by a constant. -/
theorem sum_mul_add_pow_eq (h : ∀ i < d, ∑ ω ∈ s, w ω * a ω ^ i = 0) (c : ℝ) :
    ∑ ω ∈ s, w ω * (a ω + c) ^ d = ∑ ω ∈ s, w ω * a ω ^ d := by
  simp only [add_pow, mul_sum]
  rw [sum_comm, sum_range_succ, sum_eq_zero fun i hi => ?_, zero_add]
  · exact sum_congr rfl fun ω _ => by simp
  calc ∑ ω ∈ s, w ω * (a ω ^ i * c ^ (d - i) * (d.choose i)) =
        (∑ ω ∈ s, w ω * a ω ^ i) * (c ^ (d - i) * d.choose i) := by
        rw [sum_mul]
        exact sum_congr rfl fun ω _ => by ring
    _ = 0 := by rw [h i (mem_range.1 hi), zero_mul]

/-- The double sum over two families with vanishing moments of order less than `d`. -/
theorem sum_sum_mul_add_add_pow_eq {Ω' : Type*} {s' : Finset Ω'} {w' a' : Ω' → ℝ}
    (h : ∀ i < d, ∑ ω ∈ s, w ω * a ω ^ i = 0) (h' : ∀ i < d, ∑ ω ∈ s', w' ω * a' ω ^ i = 0)
    (c : ℝ) : ∑ ω ∈ s, ∑ ω' ∈ s', w ω * w' ω' * (a ω + a' ω' + c) ^ (2 * d) =
      (2 * d).choose d * ((∑ ω ∈ s, w ω * a ω ^ d) * ∑ ω' ∈ s', w' ω' * a' ω' ^ d) := by
  have hexp : ∀ ω ω', (a ω + a' ω' + c) ^ (2 * d) =
      ∑ i ∈ range (2 * d + 1), a ω ^ i * (a' ω' + c) ^ (2 * d - i) * ((2 * d).choose i) :=
    fun ω ω' => by rw [add_assoc, add_pow]
  have hstep : ∑ ω ∈ s, ∑ ω' ∈ s', w ω * w' ω' * (a ω + a' ω' + c) ^ (2 * d) =
      ∑ i ∈ range (2 * d + 1), (2 * d).choose i *
        ((∑ ω ∈ s, w ω * a ω ^ i) * ∑ ω' ∈ s', w' ω' * (a' ω' + c) ^ (2 * d - i)) := by
    simp only [hexp, mul_sum (range (2 * d + 1))]
    refine (sum_congr rfl fun ω _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun i _ => ?_))
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun ω' _ => by ring
  rw [hstep, sum_eq_single_of_mem d (mem_range.2 (by omega)) fun i hi hid => ?_]
  · rw [two_mul, Nat.add_sub_cancel, sum_mul_add_pow_eq h']
  rcases lt_or_gt_of_ne hid with hlt | hlt
  · rw [h i hlt, zero_mul, mul_zero]
  · rw [sum_mul_add_pow_eq_zero h' c (by have := mem_range.1 hi; omega), mul_zero, mul_zero]

/-- **Even powers of a sum on a signed measure.**  If over every class the moments of order less
than `d` vanish, then the double sum with any function `κ` of the two classes is a multiple of the
square of the moment of order `d`. -/
theorem sum_sum_mul_pow_eq [DecidableEq T] (r : Ω → T) (κ : T → T → ℝ)
    (h : ∀ t, ∀ i < d, ∑ ω ∈ s with r ω = t, w ω * a ω ^ i = 0) :
    ∑ ω ∈ s, ∑ ω' ∈ s, w ω * w ω' * (a ω + a ω' + κ (r ω) (r ω')) ^ (2 * d) =
      (2 * d).choose d * (∑ ω ∈ s, w ω * a ω ^ d) ^ 2 := by
  have hfib : ∀ f : Ω → ℝ, ∑ ω ∈ s, f ω = ∑ t ∈ s.image r, ∑ ω ∈ s with r ω = t, f ω := fun f =>
    (sum_fiberwise_of_maps_to (fun ω hω => mem_image_of_mem r hω) f).symm
  rw [hfib, hfib fun ω => w ω * a ω ^ d, sq, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  refine (sum_congr rfl fun ω _ => hfib _).trans (sum_comm.trans (sum_congr rfl fun t' _ => ?_))
  rw [← sum_sum_mul_add_add_pow_eq (h t) (h t') (κ t t')]
  refine sum_congr rfl fun ω hω => sum_congr rfl fun ω' hω' => ?_
  rw [(mem_filter.1 hω).2, (mem_filter.1 hω').2]

end UniversalPairing
