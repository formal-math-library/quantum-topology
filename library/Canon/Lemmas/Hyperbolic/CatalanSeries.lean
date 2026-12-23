import Canon.Lemmas.Hyperbolic.Lobachevsky

/-!
# The Lobachevsky function at a quarter of `π`

* `Hyperbolic.tendsto_sum_lobachevsky_pi_div_four`: twice the value is the alternating sum of the
  reciprocal odd squares.
* `Hyperbolic.abs_sixteen_mul_lobachevsky_pi_div_four_sub_lt`: `16 Λ(π/4) = 7.3277` to four
  decimals.
-/

noncomputable section

open Finset Filter
open scoped Real Topology

namespace Hyperbolic

/-- Half of the difference of two neighbouring reciprocal odd squares. -/
def catalanGap (k : ℕ) : ℝ :=
  (1 / (2 * k + 1 : ℝ) ^ 2 - 1 / (2 * k + 3 : ℝ) ^ 2) / 2

theorem antitone_catalanGap : Antitone catalanGap := by
  refine antitone_nat_of_succ_le fun k => ?_
  have h0 : (0 : ℝ) ≤ k := k.cast_nonneg
  simp only [catalanGap, Nat.cast_add, Nat.cast_one]
  field_simp
  nlinarith [pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4]

/-- `Λ(π/4)` is half the alternating sum of the reciprocal odd squares. -/
theorem tendsto_sum_lobachevsky_pi_div_four :
    Tendsto (fun n => ∑ k ∈ range n, (-1 : ℝ) ^ k * catalanGap k) atTop
      (𝓝 (2 * lobachevsky (π / 4) - 1 / 2)) := by
  set a : ℕ → ℝ := fun k => (-1) ^ k / (2 * k + 1 : ℝ) ^ 2 with ha
  have key : ∀ k : ℕ, Real.sin (2 * k * (π / 4)) = if Even k then 0 else (-1) ^ (k / 2) := by
    intro k
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [if_pos ⟨j, rfl⟩, show 2 * ((j + j : ℕ) : ℝ) * (π / 4) = (j : ℕ) * π by push_cast; ring,
        Real.sin_nat_mul_pi]
    · rw [if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one j)),
        show 2 * ((2 * j + 1 : ℕ) : ℝ) * (π / 4) = π / 2 + (j : ℕ) * π by push_cast; ring,
        Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one,
        show (2 * j + 1) / 2 = j by omega]
  have hs : HasSum a (2 * lobachevsky (π / 4)) := by
    have h := (hasSum_lobachevsky (π / 4)).mul_left 2
    have hinj : Function.Injective fun j : ℕ => 2 * j + 1 := fun x y h => by
      simpa using h
    refine ((hinj.hasSum_iff fun k hk => ?_).2 h).congr_fun fun j => ?_
    · have : Even k := Nat.not_odd_iff_even.1 fun ⟨j, hj⟩ => hk ⟨j, hj.symm⟩
      simp [key, this]
    · simp only [ha, Function.comp_apply]
      rw [key, if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one j)),
        show (2 * j + 1) / 2 = j by omega]
      push_cast
      field_simp
  have hsum : ∀ n, ∑ k ∈ range n, (-1 : ℝ) ^ k * catalanGap k =
      ∑ k ∈ range n, a k + (-1) ^ n / (2 * (2 * n + 1 : ℝ) ^ 2) - 1 / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ, ih]
      simp only [catalanGap, ha, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp
      ring
  simp only [hsum]
  refine Tendsto.sub_const ?_ _
  simpa [ha, div_div, mul_comm] using
    hs.tendsto_sum_nat.add ((hs.summable.tendsto_atTop_zero).div_const 2)

/-- **`16 Λ(π/4) = 7.3277` to four decimals.** -/
theorem abs_sixteen_mul_lobachevsky_pi_div_four_sub_lt :
    |16 * lobachevsky (π / 4) - 7.3277| < 0.00005 := by
  have h₁ := antitone_catalanGap.alternating_series_le_tendsto
    tendsto_sum_lobachevsky_pi_div_four 36
  have h₂ := antitone_catalanGap.tendsto_le_alternating_series
    tendsto_sum_lobachevsky_pi_div_four 36
  norm_num [sum_range_succ, catalanGap] at h₁ h₂
  rw [abs_lt]
  constructor <;> linarith

end Hyperbolic

end
