/-
The exponents of a slope in the operators of the elliptic Hall algebra.
-/
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exponents of a slope

For a vector `(N, M)` with `N > 0` the numbers `⌊i M / N⌋ - ⌊(i - 1) M / N⌋`, `i = 1, …, N`, are the
steps of the highest lattice path below the segment from `0` to `(N, M)`.

## Main definitions

* `FurtherNotions.HilbertAction.slopeExponents N M`: the list of these numbers.

## Main results

* `FurtherNotions.HilbertAction.slopeExponents_add`: the list of a sum of two vectors of determinant `1`.
-/

namespace FurtherNotions.HilbertAction

/-- The exponents `⌊i M / N⌋ - ⌊(i - 1) M / N⌋`, `i = 1, …, N`, of the slope `M / N`. -/
def slopeExponents (N : ℕ) (M : ℤ) : List ℤ :=
  (List.range N).map fun i : ℕ => ((i : ℤ) + 1) * M / N - i * M / N

/-- There are `N` exponents. -/
@[simp]
theorem length_slopeExponents (N : ℕ) (M : ℤ) : (slopeExponents N M).length = N := by
  simp [slopeExponents]

/-- One box has the exponent `M`. -/
@[simp]
theorem slopeExponents_one (M : ℤ) : slopeExponents 1 M = [M] := by
  simp [slopeExponents]

/-- The integral part of a quotient is known from the two inequalities. -/
theorem ediv_eq_of_le_of_lt {x d p : ℤ} (hd : 0 < d) (h1 : d * p ≤ x) (h2 : x < d * (p + 1)) :
    x / d = p := by
  refine le_antisymm (Int.lt_add_one_iff.1 ?_) ?_
  · exact Int.ediv_lt_of_lt_mul hd (by linarith [mul_comm d (p + 1)])
  · exact (Int.le_ediv_iff_mul_le hd).2 (by linarith [mul_comm d p])

/-- Below the first of two vectors of determinant `1` the path of the sum is that of the vector. -/
theorem mul_add_ediv_of_le {a a' b b' i : ℤ} (ha : 0 < a) (ha' : 0 < a') (h : a * b' - a' * b = 1)
    (h0 : 0 ≤ i) (hi : i ≤ a) : i * (b + b') / (a + a') = i * b / a := by
  have h1 := Int.mul_ediv_add_emod (i * b) a
  have h2 := Int.emod_nonneg (i * b) ha.ne'
  have h3 := Int.emod_lt_of_pos (i * b) ha
  generalize i * b / a = p at *
  generalize i * b % a = r at *
  have key : a * (i * (b + b')) = (a + a') * (i * b) + i := by linear_combination i * h
  refine ediv_eq_of_le_of_lt (by linarith) (le_of_mul_le_mul_left ?_ ha)
    (lt_of_mul_lt_mul_left ?_ ha.le)
  · rw [key]
    nlinarith
  · rw [key]
    nlinarith

/-- Beyond the first of two vectors of determinant `1` the path of the sum is that of the second
one, moved. -/
theorem add_mul_add_ediv_of_le {a a' b b' j : ℤ} (ha : 0 < a) (ha' : 0 < a')
    (h : a * b' - a' * b = 1) (h0 : 0 ≤ j) (hj : j ≤ a') :
    (a + j) * (b + b') / (a + a') = b + j * b' / a' := by
  have h1 := Int.mul_ediv_add_emod (j * b') a'
  have h2 := Int.emod_nonneg (j * b') ha'.ne'
  have h3 := Int.emod_lt_of_pos (j * b') ha'
  generalize j * b' / a' = p at *
  generalize j * b' % a' = r at *
  have key : a' * ((a + j) * (b + b')) = (a + a') * (a' * b + j * b') + (a' - j) := by
    linear_combination (a' - j) * h
  refine ediv_eq_of_le_of_lt (by linarith) (le_of_mul_le_mul_left ?_ ha')
    (lt_of_mul_lt_mul_left ?_ ha'.le)
  · rw [key]
    nlinarith
  · rw [key]
    nlinarith

/-- **The exponents of a sum**: those of the two vectors of determinant `1` one after the other. -/
theorem slopeExponents_add {a a' : ℕ} {b b' : ℤ} (ha : 0 < a) (ha' : 0 < a')
    (h : a * b' - a' * b = 1) :
    slopeExponents (a + a') (b + b') = slopeExponents a b ++ slopeExponents a' b' := by
  have ha1 : (0 : ℤ) < a := by exact_mod_cast ha
  have ha2 : (0 : ℤ) < a' := by exact_mod_cast ha'
  rw [slopeExponents, List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    have hi' : ((i : ℤ) + 1) ≤ a := by exact_mod_cast List.mem_range.1 hi
    rw [Nat.cast_add, mul_add_ediv_of_le ha1 ha2 h (by positivity) hi',
      mul_add_ediv_of_le ha1 ha2 h (by positivity) (by linarith)]
  · refine List.map_congr_left fun i hi => ?_
    have hi' : ((i : ℤ) + 1) ≤ a' := by exact_mod_cast List.mem_range.1 hi
    simp only [Function.comp_apply, Nat.cast_add]
    rw [add_assoc, add_mul_add_ediv_of_le ha1 ha2 h (by positivity) hi',
      add_mul_add_ediv_of_le ha1 ha2 h (by positivity) (by linarith)]
    ring

end FurtherNotions.HilbertAction
