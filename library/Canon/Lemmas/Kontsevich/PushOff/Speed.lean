/-
A bound of the inverse of the derivative of a Morse function on a monotone arc.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# The speed of a Morse function on a monotone arc

On an arc without critical points inside, whose ends may be nondegenerate critical points, the
inverse of the derivative of a function is at most a constant times the sum of the inverse square
roots of the distances of its value to the values at the two ends.

## Main results

* `Kontsevich.PushOff.exists_inv_abs_deriv_le`: the bound.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Kontsevich.PushOff

/-- Near a nondegenerate critical point, the square root of the distance to the critical value is at
most a constant times the derivative. -/
theorem eventually_sqrt_le_abs_deriv {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (hh' : Differentiable ℝ (deriv h)) {x₀ : ℝ} (h0 : deriv h x₀ = 0)
    (h1 : deriv (deriv h) x₀ ≠ 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ x in 𝓝 x₀, √|h x - h x₀| ≤ D * |deriv h x| := by
  set k := |deriv (deriv h) x₀| with hk
  have hk0 : 0 < k := abs_pos.2 h1
  have hlin : ∀ᶠ x in 𝓝 x₀, |deriv h x - (x - x₀) * deriv (deriv h) x₀| ≤ k / 2 * |x - x₀| := by
    filter_upwards [(hh' x₀).hasDerivAt.isLittleO.def (half_pos hk0)] with x hx
    simpa [h0, mul_comm] using hx
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hlin
  refine ⟨√(3 / 2 * k) * (2 / k), by positivity,
    Metric.eventually_nhds_iff.2 ⟨r, hr, fun x hx => ?_⟩⟩
  have hlow : ∀ y, dist y x₀ < r → k / 2 * |y - x₀| ≤ |deriv h y| ∧
      |deriv h y| ≤ 3 / 2 * k * |y - x₀| := by
    intro y hy
    have h2 := hball hy
    have h3 : |(y - x₀) * deriv (deriv h) x₀| = k * |y - x₀| := by rw [abs_mul, ← hk, mul_comm]
    have h4 := abs_sub_abs_le_abs_sub ((y - x₀) * deriv (deriv h) x₀) (deriv h y)
    have h5 := abs_sub_abs_le_abs_sub (deriv h y) ((y - x₀) * deriv (deriv h) x₀)
    rw [abs_sub_comm] at h4
    constructor <;> linarith
  have hval : |h x - h x₀| ≤ 3 / 2 * k * |x - x₀| * |x - x₀| := by
    have hconv : ∀ y ∈ uIcc x₀ x, ‖deriv h y‖ ≤ 3 / 2 * k * |x - x₀| := by
      intro y hy
      have h2 : |y - x₀| ≤ |x - x₀| := abs_sub_left_of_mem_uIcc hy
      refine (hlow y (lt_of_le_of_lt (by rwa [Real.dist_eq, Real.dist_eq]) hx)).2.trans ?_
      gcongr
    have := Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ => hh y) hconv (convex_uIcc x₀ x)
      left_mem_uIcc right_mem_uIcc
    simpa using this
  calc √|h x - h x₀| ≤ √(3 / 2 * k * |x - x₀| * |x - x₀|) := Real.sqrt_le_sqrt hval
    _ = √(3 / 2 * k) * |x - x₀| := by
      rw [mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (abs_nonneg _)]
    _ ≤ √(3 / 2 * k) * (2 / k * |deriv h x|) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      rw [div_mul_eq_mul_div, le_div_iff₀ hk0]
      linarith [(hlow x hx).1]
    _ = _ := by ring

/-- **The speed on a monotone arc.** Let a function have no critical points inside an arc, and let
the ends be nondegenerate if they are critical. Then the inverse of its derivative is at most a
constant times the sum of the inverse square roots of the distances to the values at the ends. -/
theorem exists_inv_abs_deriv_le {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (hh' : Differentiable ℝ (deriv h)) {a b : ℝ} (hne : ∀ x ∈ Ioo a b, deriv h x ≠ 0)
    (hM : ∀ x ∈ Icc a b, deriv h x = 0 → deriv (deriv h) x ≠ 0)
    (hinj : ∀ x ∈ Ioo a b, h x ≠ h a ∧ h x ≠ h b) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ Ioo a b,
      |deriv h x|⁻¹ ≤ D * ((√|h x - h a|)⁻¹ + (√|h x - h b|)⁻¹) := by
  have hpos : ∀ x ∈ Ioo a b, ∀ c, c = a ∨ c = b → 0 < √|h x - h c| := by
    rintro x hx c (rfl | rfl)
    · exact Real.sqrt_pos.2 (abs_pos.2 (sub_ne_zero.2 (hinj x hx).1))
    · exact Real.sqrt_pos.2 (abs_pos.2 (sub_ne_zero.2 (hinj x hx).2))
  suffices key : ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ Icc a b, x ∈ Ioo a b →
      |deriv h x|⁻¹ ≤ D * ((√|h x - h a|)⁻¹ + (√|h x - h b|)⁻¹) by
    obtain ⟨D, hD, key⟩ := key
    exact ⟨D, hD, fun x hx => key x (Ioo_subset_Icc_self hx) hx⟩
  refine isCompact_Icc.induction_on (p := fun S => ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ S, x ∈ Ioo a b →
      |deriv h x|⁻¹ ≤ D * ((√|h x - h a|)⁻¹ + (√|h x - h b|)⁻¹))
    ⟨0, le_rfl, fun x hx => absurd hx (notMem_empty x)⟩ ?_ ?_ ?_
  · rintro S S' hS ⟨D, hD, h'⟩
    exact ⟨D, hD, fun x hx => h' x (hS hx)⟩
  · rintro S S' ⟨D, hD, h1⟩ ⟨D', hD', h2⟩
    refine ⟨max D D', le_max_of_le_left hD, fun x hx hxab => ?_⟩
    have h0 : 0 ≤ (√|h x - h a|)⁻¹ + (√|h x - h b|)⁻¹ := by positivity
    rcases hx with hx | hx
    · exact (h1 x hx hxab).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)
    · exact (h2 x hx hxab).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h0)
  · intro x₀ hx₀
    suffices hev : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ x in 𝓝 x₀, x ∈ Ioo a b →
        |deriv h x|⁻¹ ≤ D * ((√|h x - h a|)⁻¹ + (√|h x - h b|)⁻¹) by
      obtain ⟨D, hD, hev⟩ := hev
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hev, D, hD, fun x hx => hx⟩
    by_cases h0 : deriv h x₀ = 0
    · obtain ⟨D, hD, hev⟩ := eventually_sqrt_le_abs_deriv hh hh' h0 (hM x₀ hx₀ h0)
      refine ⟨D, hD, hev.mono fun x hx hxab => ?_⟩
      have hend : x₀ = a ∨ x₀ = b := by
        by_contra hcon
        rw [not_or] at hcon
        exact hne x₀ ⟨lt_of_le_of_ne hx₀.1 (Ne.symm hcon.1), lt_of_le_of_ne hx₀.2 hcon.2⟩ h0
      have h1 := hpos x hxab x₀ hend
      have h2 : |deriv h x|⁻¹ ≤ D * (√|h x - h x₀|)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ h1, inv_mul_le_iff₀ (abs_pos.2 (hne x hxab)), mul_comm]
        exact hx
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ hD)
      rcases hend with rfl | rfl
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)
    · have h1 : 0 < |deriv h x₀| := abs_pos.2 h0
      refine ⟨2 * |deriv h x₀|⁻¹ * √(|h x₀ - h a| + 1), by positivity, ?_⟩
      have e1 : ∀ᶠ x in 𝓝 x₀, |deriv h x₀| / 2 < |deriv h x| :=
        (hh'.continuous.abs.tendsto x₀).eventually (lt_mem_nhds (half_lt_self h1))
      have e2 : ∀ᶠ x in 𝓝 x₀, |h x - h a| < |h x₀ - h a| + 1 :=
        ((hh.continuous.sub continuous_const).abs.tendsto x₀).eventually
          (gt_mem_nhds (lt_add_one _))
      filter_upwards [e1, e2] with x hx1 hx2 hxab
      have h2 := hpos x hxab a (Or.inl rfl)
      have h3 : |deriv h x|⁻¹ ≤ 2 * |deriv h x₀|⁻¹ := by
        rw [← inv_inv (2 : ℝ), ← mul_inv]
        exact inv_anti₀ (by positivity) (by linarith)
      have h4 : 1 ≤ √(|h x₀ - h a| + 1) * (√|h x - h a|)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div h2]
        exact Real.sqrt_le_sqrt hx2.le
      have h5 : 0 ≤ √(|h x₀ - h a| + 1) * (√|h x - h b|)⁻¹ := by positivity
      calc |deriv h x|⁻¹ ≤ 2 * |deriv h x₀|⁻¹ * 1 := by rwa [mul_one]
        _ ≤ 2 * |deriv h x₀|⁻¹ * (√(|h x₀ - h a| + 1) * (√|h x - h a|)⁻¹ +
            √(|h x₀ - h a| + 1) * (√|h x - h b|)⁻¹) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring

end Kontsevich.PushOff

end
