/-
Points of small displacement near a short translation.
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# A short translation moves a nearby point little

A translation of small length along a geodesic of the hyperbolic plane that moves a point a
bounded distance moves some point at bounded distance from it very little: go towards the axis.

## Main results

* `Kleinian.Gluing.exists_dist_smul_le`: for the dilations of the upper half plane.
* `Kleinian.Gluing.exists_dist_apply_le`: for a map conjugate to a dilation by an isometry.
-/

open UpperHalfPlane Real

namespace Kleinian.Gluing

/-- The hyperbolic sine of half the displacement of a point by a dilation. -/
theorem sinh_half_dist_smul (a : {x : ℝ // 0 < x}) (z : ℍ) :
    sinh (dist z (a • z) / 2) = |(a : ℝ) - 1| / (2 * √a) * (‖(z : ℂ)‖ / z.im) := by
  have ha : (0 : ℝ) < a := a.2
  rw [sinh_half_dist, pos_real_im, coe_pos_real_smul, Complex.dist_eq,
    show z.im * ((a : ℝ) * z.im) = (a : ℝ) * z.im ^ 2 by ring, Real.sqrt_mul ha.le,
    Real.sqrt_sq z.im_pos.le, Complex.real_smul,
    show (z : ℂ) - ((a : ℝ) : ℂ) * (z : ℂ) = (((1 : ℝ) - a : ℝ) : ℂ) * (z : ℂ) by push_cast; ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, ← mul_assoc 2, div_mul_div_comm]

/-- For each bound `R` and each `τ` there is `R'` such that a dilation of length at most `τ` that
moves a point by at most `R` moves some point within `R'` of it by at most `2 τ`. -/
theorem exists_dist_smul_le (R : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ R' : ℝ, ∀ (a : {x : ℝ // 0 < x}) (z : ℍ), dist z (a • z) ≤ R → |log a| ≤ τ →
      ∃ z' : ℍ, dist z z' ≤ R' ∧ dist z' (a • z') ≤ 2 * τ := by
  set M := max 1 (sinh (R / 2) / sinh (τ / 2)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := one_pos.trans_le hM1
  have hs : 0 < sinh (τ / 2) := Real.sinh_pos_iff.2 (by linarith)
  refine ⟨log M, fun a z hd hlog => ?_⟩
  have ha : (0 : ℝ) < a := a.2
  set k := |(a : ℝ) - 1| / (2 * √a) with hk
  have hkτ : k ≤ sinh (τ / 2) := by
    have hs0 : 0 < √(a : ℝ) := Real.sqrt_pos.2 ha
    have hsinh : sinh (log a / 2) = ((a : ℝ) - 1) / (2 * √a) := by
      rw [Real.sinh_eq, ← neg_div, Real.exp_half, Real.exp_half, Real.exp_neg, Real.exp_log ha,
        Real.sqrt_inv]
      field_simp
      rw [Real.sq_sqrt ha.le]
    have heq : k = sinh (|log (a : ℝ)| / 2) := by
      rw [show |log (a : ℝ)| / 2 = |log (a : ℝ) / 2| by rw [abs_div, abs_two], ← Real.abs_sinh,
        hsinh, abs_div, abs_mul, abs_two, abs_of_pos hs0]
    rw [heq]
    exact Real.sinh_le_sinh.2 (by linarith)
  have hk0 : 0 ≤ k := by positivity
  have hz := sinh_half_dist_smul a z
  have hR : k * (‖(z : ℂ)‖ / z.im) ≤ sinh (R / 2) := by
    rw [← hz]; exact Real.sinh_le_sinh.2 (by linarith)
  let z' : ℍ := ⟨⟨z.re, M * z.im⟩, mul_pos hM0 z.im_pos⟩
  refine ⟨z', ?_, ?_⟩
  · rw [dist_of_re_eq (show z.re = z'.re from rfl), Real.dist_eq,
      show z'.im = M * z.im from rfl, Real.log_mul hM0.ne' z.im_ne_zero, abs_sub_comm,
      add_sub_cancel_right, abs_of_nonneg (Real.log_nonneg hM1)]
  · have hnorm : ‖(z' : ℂ)‖ / z'.im ≤ ‖(z : ℂ)‖ / z.im / M + 1 := by
      rw [show z'.im = M * z.im from rfl, div_div, mul_comm z.im M, ← sub_le_iff_le_add',
        ← sub_div, div_le_one (mul_pos hM0 z.im_pos)]
      have hre : |z.re| ≤ ‖(z : ℂ)‖ := Complex.abs_re_le_norm _
      have := Complex.norm_le_abs_re_add_abs_im (z' : ℂ)
      rw [show (z' : ℂ).re = z.re from rfl, show (z' : ℂ).im = M * z.im from rfl,
        abs_of_pos (mul_pos hM0 z.im_pos)] at this
      linarith
    have hmain : sinh (dist z' (a • z') / 2) ≤ sinh τ := by
      rw [sinh_half_dist_smul a z']
      calc k * (‖(z' : ℂ)‖ / z'.im) ≤ k * (‖(z : ℂ)‖ / z.im / M + 1) :=
            mul_le_mul_of_nonneg_left hnorm hk0
        _ = k * (‖(z : ℂ)‖ / z.im) / M + k := by ring
        _ ≤ sinh (τ / 2) + sinh (τ / 2) := by
            refine add_le_add ((div_le_iff₀ hM0).2 (hR.trans ?_)) hkτ
            rw [mul_comm, ← div_le_iff₀ hs]
            exact le_max_right _ _
        _ ≤ sinh τ := by
            rw [show sinh τ = sinh (2 * (τ / 2)) by ring_nf, Real.sinh_two_mul]
            nlinarith [Real.one_le_cosh (τ / 2)]
    linarith [Real.sinh_le_sinh.1 hmain]

/-- The same for a map that an isometry of the half plane conjugates to a dilation. -/
theorem exists_dist_apply_le (R : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ R' : ℝ, ∀ (e : ℍ ≃ᵢ ℍ) (f : ℍ → ℍ) (a : {x : ℝ // 0 < x}) (z : ℍ),
      (∀ w, e (f w) = a • e w) → dist z (f z) ≤ R → |log a| ≤ τ →
      ∃ z' : ℍ, dist z z' ≤ R' ∧ dist z' (f z') ≤ 2 * τ := by
  obtain ⟨R', hR'⟩ := exists_dist_smul_le R hτ
  refine ⟨R', fun e f a z hconj hd hlog => ?_⟩
  obtain ⟨w, hw₁, hw₂⟩ := hR' a (e z) (by rwa [← hconj, e.dist_eq]) hlog
  refine ⟨e.symm w, ?_, ?_⟩
  · rwa [← e.dist_eq, e.apply_symm_apply]
  · rwa [← e.dist_eq, hconj, e.apply_symm_apply]

end Kleinian.Gluing
