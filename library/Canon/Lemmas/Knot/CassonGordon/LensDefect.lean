/-
The arithmetic of the signature defects of the lens spaces `L(N, 2)`.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.SuccPred
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signature defects of the lens spaces `L(N, 2)`

The lens space `L(N, 2)` bounds, in multiples, a quotient of a product of two cyclic covers of
the sphere.  Its signature defect at the `k`-th character is, up to a factor `-N ^ 2`, the
difference at `k` and at `0` of the sum of the products `sawtooth l * sawtooth (k - 2 l)` of
sawtooth values.  For odd `N` the difference is `N (k (N - k) - N)`.  For `N = d ^ 2` and
`k = a d` the defect is `1 - a (d - a)`, whose absolute value is at most `1` only for small `d`:
this is the computation by which Casson and Gordon show that twist knots are not slice.

## Main results

* `Knot.LensDefect.sawtoothSum_sub_sawtoothSum_zero`: the closed form.
* `Knot.LensDefect.defect_mul`: the value `1 - a (d - a)` at the multiples of `d`.
* `Knot.LensDefect.one_lt_abs_defect_mul`: its absolute value exceeds one for `5 ≤ d`.
-/

open Finset

namespace Knot.LensDefect

/-- The sawtooth of period `N`, scaled by `2 N`: `0` at the multiples of `N` and otherwise
`2 r - N` for the residue `r`. -/
def sawtooth (N x : ℤ) : ℤ := if x % N = 0 then 0 else 2 * (x % N) - N

/-- The sum of the products of sawtooth values at the pairs `(l, j)` with `j + 2 l ≡ k`. -/
def sawtoothSum (N k : ℤ) : ℤ := ∑ l ∈ Ico 1 N, sawtooth N l * sawtooth N (k - 2 * l)

/-- The signature defect at the `k`-th character, as a rational number. -/
def defect (N k : ℤ) : ℚ := -((sawtoothSum N k - sawtoothSum N 0 : ℤ) : ℚ) / (N : ℚ) ^ 2

/-- The sum of `2 l - N` over `a ≤ l < N`. -/
theorem sum_Ico_two_mul_sub (N : ℤ) {a : ℤ} (ha : a ≤ N) :
    ∑ l ∈ Ico a N, (2 * l - N) = (N - a) * (a - 1) := by
  induction a, ha using Int.leInductionDown with
  | base => simp
  | pred a ha ih =>
    rw [← insert_Ico_add_one_left_eq_Ico (show a - 1 < N by omega), sum_insert (by simp),
      sub_add_cancel, ih]
    ring

/-- The sum of `2 l - N` over the `l` of `Ico 1 N` beyond a threshold. -/
theorem sum_ite_lt_two_mul_sub (N : ℤ) {u : ℤ} (h₀ : 0 ≤ u) (h₁ : u < N) :
    ∑ l ∈ Ico 1 N, (if u < l then 2 * l - N else 0) = (N - 1 - u) * u := by
  have : (Ico 1 N).filter (fun l => u < l) = Ico (u + 1) N := by
    ext l
    simp only [mem_filter, mem_Ico]
    omega
  rw [← sum_filter, this, sum_Ico_two_mul_sub N (by omega : u + 1 ≤ N)]
  ring

/-- A sawtooth value in `Ico 1 N`. -/
theorem sawtooth_of_mem {N l : ℤ} (hl : l ∈ Ico 1 N) : sawtooth N l = 2 * l - N := by
  rw [mem_Ico] at hl
  rw [sawtooth, Int.emod_eq_of_lt (by omega) hl.2, if_neg (by omega)]

/-- The sawtooth at `k - 2 l`, for `0 ≤ k < N` and `1 ≤ l < N`, as a linear function with jumps. -/
theorem sawtooth_sub {N k l : ℤ} (hk₀ : 0 ≤ k) (hk : k < N) (hl : l ∈ Ico 1 N) :
    sawtooth N (k - 2 * l) = 2 * (k - 2 * l) - N + (if k < 2 * l then 2 * N else 0) +
      (if k + N < 2 * l then 2 * N else 0) + (if 2 * l = k then N else 0) +
        (if 2 * l = k + N then N else 0) := by
  rw [mem_Ico] at hl
  rcases lt_or_ge k (2 * l) with h₁ | h₁
  · rcases lt_or_ge (k + N) (2 * l) with h₂ | h₂
    · have e : (k - 2 * l) % N = k - 2 * l + 2 * N := by
        rw [← Int.add_mul_emod_self_right (k - 2 * l) 2 N, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [sawtooth, e, if_neg (by omega), if_pos h₁, if_pos h₂, if_neg (by omega),
        if_neg (by omega)]
      ring
    · rcases h₂.lt_or_eq with h₃ | h₃
      · have e : (k - 2 * l) % N = k - 2 * l + N := by
          rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [sawtooth, e, if_neg (by omega), if_pos h₁, if_neg (by omega), if_neg (by omega),
          if_neg (by omega)]
        ring
      · have e : (k - 2 * l) % N = 0 := by
          rw [show k - 2 * l = -N by omega, Int.neg_emod_self]
        rw [sawtooth, if_pos e, if_pos h₁, if_neg (by omega), if_neg (by omega), if_pos h₃]
        omega
  · rcases h₁.lt_or_eq with h₃ | h₃
    · have e : (k - 2 * l) % N = k - 2 * l := Int.emod_eq_of_lt (by omega) (by omega)
      rw [sawtooth, e, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
      ring
    · have e : (k - 2 * l) % N = 0 := by rw [h₃, sub_self, Int.zero_emod]
      rw [sawtooth, if_pos e, if_neg (by omega), if_neg (by omega), if_pos h₃, if_neg (by omega)]
      omega

/-- The difference at `k` and at `0` of the linear parts is zero. -/
theorem sum_mul_two_mul (N k : ℤ) (hN : 1 ≤ N) :
    ∑ l ∈ Ico 1 N, (2 * l - N) * (2 * k) = 0 := by
  rw [← sum_mul, sum_Ico_two_mul_sub N hN, sub_self, mul_zero, zero_mul]

/-- The sawtooth sum, split along the jumps. -/
theorem sawtoothSum_eq {N k : ℤ} (hk₀ : 0 ≤ k) (hk : k < N) :
    sawtoothSum N k = (∑ l ∈ Ico 1 N, (2 * l - N) * (-4 * l - N)) +
      2 * N * (∑ l ∈ Ico 1 N, if k / 2 < l then 2 * l - N else 0) +
      2 * N * (∑ l ∈ Ico 1 N, if (k + N) / 2 < l then 2 * l - N else 0) +
      N * (∑ l ∈ Ico 1 N, if 2 * l = k then 2 * l - N else 0) +
      N * (∑ l ∈ Ico 1 N, if 2 * l = k + N then 2 * l - N else 0) := by
  conv_rhs => enter [1, 1, 1, 1]; rw [← add_zero (∑ l ∈ Ico 1 N, (2 * l - N) * (-4 * l - N))]
  conv_rhs => enter [1, 1, 1, 1, 2]; rw [← sum_mul_two_mul N k (by omega)]
  simp only [sawtoothSum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun l hl => ?_
  rw [sawtooth_of_mem hl, sawtooth_sub hk₀ hk hl]
  simp only [show k / 2 < l ↔ k < 2 * l by omega, show (k + N) / 2 < l ↔ k + N < 2 * l by omega]
  split_ifs <;> ring

/-- **The closed form of the defects of `L(N, 2)`.** -/
theorem sawtoothSum_sub_sawtoothSum_zero {N k : ℤ} (hN : Odd N) (hk₀ : 0 < k) (hk : k < N) :
    sawtoothSum N k - sawtoothSum N 0 = N * (k * (N - k) - N) := by
  obtain ⟨M, rfl⟩ := hN
  have z₀ : ∀ j : ℤ, j ∉ Set.range (fun l : ℤ => 2 * l) →
      (∑ l ∈ Ico 1 (2 * M + 1), if 2 * l = j then 2 * l - (2 * M + 1) else 0) = 0 :=
    fun j hj => sum_eq_zero fun l _ => if_neg fun h => hj ⟨l, h⟩
  have z₁ : ∀ u : ℤ, 1 ≤ u → u < 2 * M + 1 →
      (∑ l ∈ Ico 1 (2 * M + 1), if 2 * l = 2 * u then 2 * l - (2 * M + 1) else 0) =
        2 * u - (2 * M + 1) := by
    intro u h₁ h₂
    simp only [mul_right_inj' (two_ne_zero' ℤ), sum_ite_eq', mem_Ico, and_self, h₁, h₂, if_true]
  rw [sawtoothSum_eq hk₀.le hk, sawtoothSum_eq le_rfl (by omega)]
  have e₀ : ((0 : ℤ) + (2 * M + 1)) / 2 = M := by omega
  have o₀ : (∑ l ∈ Ico 1 (2 * M + 1), if 2 * l = 0 then 2 * l - (2 * M + 1) else 0) = 0 :=
    sum_eq_zero fun l hl => if_neg (by rw [mem_Ico] at hl; omega)
  have o₁ : (∑ l ∈ Ico 1 (2 * M + 1),
      if 2 * l = (0 : ℤ) + (2 * M + 1) then 2 * l - (2 * M + 1) else 0) = 0 :=
    sum_eq_zero fun l _ => if_neg (by omega)
  rw [o₀, o₁, Int.zero_ediv, e₀, sum_ite_lt_two_mul_sub _ le_rfl (by omega),
    sum_ite_lt_two_mul_sub _ (by omega) (by omega)]
  obtain ⟨h, rfl⟩ | ⟨h, rfl⟩ := Int.even_or_odd k
  · rw [show (h + h) / 2 = h by omega, show (h + h + (2 * M + 1)) / 2 = h + M by omega,
      sum_ite_lt_two_mul_sub _ (by omega) (by omega),
      sum_ite_lt_two_mul_sub _ (by omega) (by omega), ← two_mul h,
      z₁ h (by omega) (by omega), z₀ _ (by rintro ⟨l, hl⟩; simp only at hl; omega)]
    ring
  · rw [show (2 * h + 1) / 2 = h by omega,
      show (2 * h + 1 + (2 * M + 1)) / 2 = h + M + 1 by omega,
      sum_ite_lt_two_mul_sub _ (by omega) (by omega),
      sum_ite_lt_two_mul_sub _ (by omega) (by omega),
      z₀ _ (by rintro ⟨l, hl⟩; simp only at hl; omega),
      show 2 * h + 1 + (2 * M + 1) = 2 * (h + M + 1) by ring, z₁ _ (by omega) (by omega)]
    ring

/-- At the multiples `a d` of `d` the defect of `L(d ^ 2, 2)` is `1 - a (d - a)`. -/
theorem defect_mul {d a : ℤ} (hd : Odd d) (ha₀ : 0 < a) (ha : a < d) :
    defect (d ^ 2) (a * d) = 1 - (a * (d - a) : ℤ) := by
  have hd₀ : 0 < d := ha₀.trans ha
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd₀.ne'
  rw [defect, sawtoothSum_sub_sawtoothSum_zero hd.pow (mul_pos ha₀ hd₀)
    (by rw [sq]; exact mul_lt_mul_of_pos_right ha hd₀)]
  push_cast
  field_simp
  ring

/-- For `5 ≤ d` the defect at every nonzero multiple of `d` is bigger than one in absolute
value. -/
theorem one_lt_abs_defect_mul {d a : ℤ} (hd : Odd d) (hd₅ : 5 ≤ d) (ha₀ : 0 < a) (ha : a < d) :
    1 < |defect (d ^ 2) (a * d)| := by
  have h : 3 ≤ a * (d - a) := by
    rcases eq_or_lt_of_le (show 1 ≤ a by omega) with rfl | h₂
    · omega
    · nlinarith
  have h' : (3 : ℚ) ≤ ((a * (d - a) : ℤ) : ℚ) := by exact_mod_cast h
  rw [defect_mul hd ha₀ ha, abs_of_nonpos (by linarith)]
  linarith

end Knot.LensDefect
