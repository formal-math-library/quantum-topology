/-
A polynomial with zeros at the first natural numbers and values in the unit interval.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LogDeriv

/-!
# The profile of a row of strips

The polynomial `p n y = ∏ k < n, (y - k) / (k + 1)` has simple zeros at `0, …, n - 1`, its values
have modulus at most one exactly on the interval from `-1` to `n`, with modulus one only at the
ends, and its derivative does not vanish there.

## Main definitions

* `Knot.SeifertRealisation.profile`
-/

open scoped ContDiff

namespace Knot.SeifertRealisation

/-- The polynomial with zeros at the first `n` natural numbers that has the value one at `n`. -/
noncomputable def profile (n : ℕ) (y : ℝ) : ℝ :=
  ∏ k ∈ Finset.range n, (y - k) / (k + 1)

/-- The polynomial is smooth. -/
theorem contDiff_profile (n : ℕ) : ContDiff ℝ ∞ (profile n) :=
  contDiff_prod fun _ _ => (contDiff_id.sub contDiff_const).div_const _

/-- The zeros. -/
theorem profile_eq_zero_iff {n : ℕ} {y : ℝ} : profile n y = 0 ↔ ∃ k < n, y = k := by
  rw [profile, Finset.prod_eq_zero_iff]
  refine exists_congr fun k => and_congr Finset.mem_range ?_
  rw [div_eq_zero_iff, or_iff_left (by positivity : (k : ℝ) + 1 ≠ 0), sub_eq_zero]

/-- One more zero at the end. -/
theorem profile_succ (n : ℕ) (y : ℝ) : profile (n + 1) y = profile n y * ((y - n) / (n + 1)) :=
  Finset.prod_range_succ _ n

/-- One more zero at the beginning. -/
theorem profile_succ' (n : ℕ) (y : ℝ) :
    profile (n + 1) y = y / (n + 1) * profile n (y - 1) := by
  induction n with
  | zero => simp [profile]
  | succ n ih =>
    rw [profile_succ, ih, profile_succ n (y - 1)]
    push_cast
    field_simp
    ring

/-- The value at the right end. -/
theorem profile_self (n : ℕ) : profile n n = 1 := by
  induction n with
  | zero => simp [profile]
  | succ n ih =>
    rw [profile_succ']
    push_cast
    rw [add_sub_cancel_right, ih, mul_one, div_self (by positivity)]

/-- The value at the left end. -/
theorem profile_neg_one (n : ℕ) : profile n (-1) = (-1) ^ n := by
  rw [profile, Finset.prod_congr rfl (g := fun _ => (-1 : ℝ)) fun k _ => ?_, Finset.prod_const,
    Finset.card_range]
  rw [div_eq_iff (by positivity)]
  ring

/-- Between the ends the modulus is less than one. -/
theorem abs_profile_lt_one {n : ℕ} (hn : n ≠ 0) {y : ℝ} (h1 : -1 < y) (h2 : y < n) :
    |profile n y| < 1 := by
  induction n generalizing y with
  | zero => exact absurd rfl hn
  | succ n ih =>
    have hpos : (0 : ℝ) < n + 1 := by positivity
    push_cast at h2
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simpa [profile, abs_lt] using ⟨h1, by simpa using h2⟩
    · rcases lt_or_ge y n with h | h
      · rw [profile_succ, abs_mul]
        refine mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) (ih hn'.ne' h1 h) ?_
        rw [abs_div, abs_of_pos hpos, div_le_one hpos, abs_le]
        constructor <;> linarith
      · have h0 : (1 : ℝ) ≤ n := by exact_mod_cast hn'
        rw [profile_succ', abs_mul, mul_comm]
        refine mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _)
          (ih hn'.ne' (by linarith) (by linarith)) ?_
        rw [abs_div, abs_of_pos hpos, div_le_one hpos, abs_le]
        constructor <;> linarith

/-- Outside the interval the modulus is greater than one. -/
theorem one_lt_abs_profile {n : ℕ} (hn : n ≠ 0) {y : ℝ} (h : y < -1 ∨ n < y) :
    1 < |profile n y| := by
  induction n generalizing y with
  | zero => exact absurd rfl hn
  | succ n ih =>
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have hn0 : (0 : ℝ) ≤ n := by positivity
    push_cast at h
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simpa [profile, lt_abs, lt_neg, or_comm] using h
    · rcases h with h | h
      · rw [profile_succ, abs_mul]
        refine one_lt_mul_of_lt_of_le (ih hn'.ne' (Or.inl h)) ?_
        rw [abs_div, abs_of_pos hpos, one_le_div hpos, le_abs]
        right
        linarith
      · rw [profile_succ', abs_mul, mul_comm]
        refine one_lt_mul_of_lt_of_le (ih hn'.ne' (Or.inr (by linarith))) ?_
        rw [abs_div, abs_of_pos hpos, one_le_div hpos, le_abs]
        left
        linarith

/-- The modulus is at most one exactly on the interval. -/
theorem abs_profile_le_one_iff {n : ℕ} (hn : n ≠ 0) {y : ℝ} :
    |profile n y| ≤ 1 ↔ y ∈ Set.Icc (-1 : ℝ) n := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · by_contra hy
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
    exact absurd h (not_le.2 (one_lt_abs_profile hn hy))
  · rcases h1.eq_or_lt with rfl | h1
    · rw [profile_neg_one, abs_pow, abs_neg, abs_one, one_pow]
    rcases h2.eq_or_lt with rfl | h2
    · rw [profile_self, abs_one]
    exact (abs_profile_lt_one hn h1 h2).le

/-- The derivative does not vanish at the zeros and at the ends of the interval. -/
theorem deriv_profile_ne_zero {n : ℕ} (hn : n ≠ 0) {y : ℝ}
    (h : profile n y = 0 ∨ |profile n y| = 1) : deriv (profile n) y ≠ 0 := by
  have hd : ∀ (k : ℕ) (x : ℝ), HasDerivAt (fun y : ℝ => (y - k) / (k + 1)) (1 / (k + 1)) x :=
    fun k x => ((hasDerivAt_id x).sub_const _).div_const _
  rcases h with h | h
  · obtain ⟨k, hk, rfl⟩ := profile_eq_zero_iff.1 h
    have hsplit : profile n = fun y : ℝ => (y - k) / (k + 1) *
        ∏ j ∈ (Finset.range n).erase k, (y - j) / (j + 1) :=
      funext fun y => (Finset.mul_prod_erase _ _ (Finset.mem_range.2 hk)).symm
    have hQ : DifferentiableAt ℝ (fun y : ℝ => ∏ j ∈ (Finset.range n).erase k,
        (y - j) / ((j : ℝ) + 1)) k := by fun_prop
    rw [hsplit, ((hd k k).fun_mul hQ.hasDerivAt).deriv, sub_self, zero_div, zero_mul, add_zero]
    refine mul_ne_zero (by positivity) (Finset.prod_ne_zero_iff.2 fun j hj => ?_)
    exact div_ne_zero (sub_ne_zero.2 (by exact_mod_cast (Finset.ne_of_mem_erase hj).symm))
      (by positivity)
  · have hy : y = -1 ∨ y = n := by
      by_contra hy
      obtain ⟨h1, h2⟩ := not_or.1 hy
      obtain ⟨h3, h4⟩ := (abs_profile_le_one_iff hn).1 h.le
      exact (abs_profile_lt_one hn (lt_of_le_of_ne h3 (Ne.symm h1)) (lt_of_le_of_ne h4 h2)).ne h
    have hne : ∀ k ∈ Finset.range n, (y - k) / ((k : ℝ) + 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.1 fun h0 => by
        change profile n y = 0 at h0
        rw [h0, abs_zero] at h
        exact zero_ne_one h
    have hlog : logDeriv (profile n) y = ∑ k ∈ Finset.range n, 1 / (y - k) := by
      refine (logDeriv_prod hne fun k _ => (hd k y).differentiableAt).trans
        (Finset.sum_congr rfl fun k _ => ?_)
      rw [logDeriv_apply, (hd k y).deriv, div_div_div_cancel_right₀ (by positivity)]
    intro h0
    rw [logDeriv_apply, h0, zero_div] at hlog
    have hne' : (Finset.range n).Nonempty := Finset.nonempty_range_iff.2 hn
    rcases hy with rfl | rfl
    · refine (Finset.sum_neg (fun k _ => ?_) hne').ne hlog.symm
      exact one_div_neg.2 (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    · refine (Finset.sum_pos (fun k hk => ?_) hne').ne hlog
      exact one_div_pos.2 (sub_pos.2 (by exact_mod_cast Finset.mem_range.1 hk))

end Knot.SeifertRealisation
