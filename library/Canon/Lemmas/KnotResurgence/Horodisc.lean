import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex

/-!
# Horodiscs tangent to the real axis at `0`

For `R > 0` the points with `Im (-1/τ) > R` form a disc tangent to the real axis at `0`; those with
`Im (-1/τ) > 0` are the upper half-plane.

## Main results

* `Resurgence.horodisc_eq_ball`: the horodiscs are discs.
* `Resurgence.not_analyticOn_upperHalfPlane_of_eq`: the function `1 / (1 + i τ)` near `0` does not
  continue to the upper half-plane.
-/

open Complex Filter

open scoped Topology

namespace Resurgence

/-- The imaginary part of `-1/τ`. -/
theorem im_neg_one_div (τ : ℂ) : (-1 / τ).im = τ.im / normSq τ := by
  simp [div_eq_mul_inv, inv_im]

/-- A **horodisc** is a disc tangent to the real axis at `0`. -/
theorem horodisc_eq_ball {R : ℝ} (hR : 0 < R) :
    {τ : ℂ | R < (-1 / τ).im} = Metric.ball (I / (2 * R : ℝ)) (1 / (2 * R)) := by
  ext τ
  rw [Set.mem_ofPred_eq, mem_ball_iff_norm, ← sq_lt_sq₀ (norm_nonneg _) (by positivity),
    ← normSq_eq_norm_sq, im_neg_one_div]
  rcases eq_or_ne τ 0 with rfl | h
  · have h : normSq (0 - I / (2 * R : ℝ)) = (1 / (2 * R)) ^ 2 := by
      rw [zero_sub, normSq_neg, normSq_div, normSq_I, normSq_ofReal]
      ring
    simp only [h, lt_self_iff_false, zero_im, zero_div, hR.le.not_gt]
  have h1 : 0 < normSq τ := normSq_pos.2 h
  have h3 : (τ - I / (2 * R : ℝ)).re = τ.re := by simp [div_re]
  have h4 : (τ - I / (2 * R : ℝ)).im = τ.im - 1 / (2 * R) := by
    rw [sub_im, div_ofReal_im, I_im]
  have h5 : τ.re * τ.re + (τ.im - 1 / (2 * R)) * (τ.im - 1 / (2 * R)) - (1 / (2 * R)) ^ 2 =
      (R * (τ.re * τ.re + τ.im * τ.im) - τ.im) / R := by
    field_simp
    ring
  rw [lt_div_iff₀ h1, normSq_apply, normSq_apply, h3, h4, ← sub_neg,
    ← sub_neg (b := (1 / (2 * R)) ^ 2), h5, div_neg_iff]
  exact ⟨fun h => .inr ⟨h, hR⟩, fun h => (h.resolve_left fun h => hR.le.not_gt h.2).1⟩

/-- No analytic function on the upper half-plane equals `1 / (1 + i τ)` at the points `s i` with `s`
small and positive: this has a pole at `i`. -/
theorem not_analyticOn_upperHalfPlane_of_eq {G : ℂ → ℂ}
    (hG : AnalyticOn ℂ G {τ | 0 < (-1 / τ).im}) {r : ℝ} (hr : 0 < r)
    (h : ∀ s ∈ Set.Ioo 0 r, G (s * I) = 1 / (1 - s)) : False := by
  have hU : {τ : ℂ | 0 < (-1 / τ).im} = {τ | 0 < τ.im} := by
    ext τ
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, im_neg_one_div]
    rcases eq_or_ne τ 0 with rfl | h
    · simp
    · exact div_pos_iff_of_pos_right (normSq_pos.2 h)
  have ho : IsOpen {τ : ℂ | 0 < τ.im} := isOpen_lt continuous_const continuous_im
  rw [hU, ho.analyticOn_iff_analyticOnNhd] at hG
  set c : ℝ := min r 1 / 2 with hc
  have hc0 : 0 < c := by positivity
  have hcr : c < r := by linarith [min_le_left r 1]
  have hc1 : c < 1 := by linarith [min_le_right r 1]
  -- `G (1 + i τ)` is `1` near `c i` on the imaginary axis
  have heq : Set.EqOn (fun τ => G τ * (1 + I * τ)) (fun _ => 1) {τ : ℂ | 0 < τ.im} := by
    refine (hG.mul (analyticOnNhd_const.add
      (analyticOnNhd_const.mul analyticOnNhd_id))).eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      (convex_halfSpace_im_gt 0).isPreconnected (z₀ := c * I) (by simpa) ?_
    have ht : Tendsto (fun s : ℝ => (s : ℂ) * I) (𝓝[≠] c) (𝓝[≠] (c * I)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_ofReal.mul continuous_const).tendsto c).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun s hs => by simpa using hs⟩
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hc0 (lt_min hcr hc1))] with s hs
    have h1 : (1 : ℂ) - s ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast (hs.2.trans_le (min_le_right _ _)).ne'
    have h2 : I * (s * I) = -s := by linear_combination (s : ℂ) * I_sq
    change G (s * I) * (1 + I * (s * I)) = 1
    rw [h s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩, h2, ← sub_eq_add_neg, one_div_mul_cancel h1]
  have h1 : G I * (1 + I * I) = 1 := heq (x := I) (by simp)
  simp at h1

end Resurgence
