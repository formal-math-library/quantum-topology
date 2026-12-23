/-
The functions of an explicit radially symmetric vortex.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# The functions of an explicit radially symmetric vortex

With `s = r ^ N` the function `s / √(1 + s²)` of the radius is the norm of the section of a vortex
on the plane with the metric `4 N² s² / (r² (1 + s²)) |dz|²`, the pull-back of the cigar
`4 / (1 + |w|²) |dw|²` under `w = z ^ N`.

## Main definitions

* `Published3.Gauge.cigarSection N`: the norm of the section.
* `Published3.Gauge.cigarForm N`: the form of the connection.
* `Published3.Gauge.cigarMetric N`: the factor of the metric.
-/

open Filter Topology

noncomputable section

namespace Published3.Gauge

/-- The norm `s / √(1 + s²)` of the section, for `s = r ^ N`. -/
def cigarSection (N : ℕ) (r : ℝ) : ℝ := r ^ N / Real.sqrt (1 + (r ^ N) ^ 2)

/-- The form `N s² / (1 + s²)` of the connection, for `s = r ^ N`. -/
def cigarForm (N : ℕ) (r : ℝ) : ℝ := N * (r ^ N) ^ 2 / (1 + (r ^ N) ^ 2)

/-- The factor `4 N² s² / (r² (1 + s²))` of the metric, for `s = r ^ N`. -/
def cigarMetric (N : ℕ) (r : ℝ) : ℝ := 4 * N ^ 2 * (r ^ N) ^ 2 / (r ^ 2 * (1 + (r ^ N) ^ 2))

variable {N : ℕ} {r : ℝ}

private theorem hasDerivAt_pow' (hr : 0 < r) : HasDerivAt (fun t => t ^ N) (N * r ^ N / r) r := by
  refine (hasDerivAt_pow N r).congr_deriv ?_
  rcases N with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    field_simp

private theorem hasDerivAt_one_add (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => 1 + (t ^ N) ^ 2) (2 * r ^ N * (N * r ^ N / r)) r := by
  have h := (hasDerivAt_pow' (N := N) hr).pow 2
  exact HasDerivAt.const_add 1 (h.congr_deriv (by simp))

theorem hasDerivAt_cigarSection (hr : 0 < r) :
    HasDerivAt (cigarSection N) ((N - cigarForm N r) * cigarSection N r / r) r := by
  have h0 : 0 < 1 + (r ^ N) ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 h0
  refine ((hasDerivAt_pow' hr).div ((hasDerivAt_one_add hr).sqrt h0.ne') hs.ne').congr_deriv ?_
  have h2 := Real.sq_sqrt h0.le
  rw [cigarForm, cigarSection]
  field_simp
  rw [h2]

theorem hasDerivAt_cigarForm (hr : 0 < r) :
    HasDerivAt (cigarForm N) (cigarMetric N r / 2 * r * (1 - cigarSection N r ^ 2)) r := by
  have h0 : 0 < 1 + (r ^ N) ^ 2 := by positivity
  refine ((((hasDerivAt_pow' hr).pow 2).const_mul (N : ℝ)).div (hasDerivAt_one_add hr)
    h0.ne').congr_deriv ?_
  rw [cigarMetric, cigarSection, div_pow, Real.sq_sqrt h0.le]
  field_simp
  simp
  ring

theorem tendsto_cigarForm (hN : N ≠ 0) : Tendsto (cigarForm N) (𝓝[>] 0) (𝓝 0) := by
  have h1 : ContinuousAt (cigarForm N) 0 := by
    have h0 : (1 : ℝ) + (0 ^ N) ^ 2 ≠ 0 := by positivity
    unfold cigarForm
    fun_prop (disch := positivity)
  simpa [cigarForm, hN] using h1.tendsto.mono_left nhdsWithin_le_nhds

theorem tendsto_cigarSection (hN : N ≠ 0) : Tendsto (cigarSection N) atTop (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ => Real.sqrt (((r ^ N) ^ 2)⁻¹ + 1)) atTop (𝓝 1) := by
    have h2 := ((tendsto_pow_atTop (α := ℝ) two_ne_zero).comp (tendsto_pow_atTop hN)
      ).inv_tendsto_atTop.add_const 1
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp h2
  refine (by simpa using h1.inv₀ one_ne_zero : Tendsto _ atTop (𝓝 (1 : ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hs : 0 < r ^ N := pow_pos hr N
  rw [show ((r ^ N) ^ 2)⁻¹ + 1 = (1 + (r ^ N) ^ 2) / (r ^ N) ^ 2 by field_simp,
    Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hs.le, inv_div, cigarSection]

end Published3.Gauge

end
