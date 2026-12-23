/-
The seam path of the knot of a one bridge braid.
-/
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Knot
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.SideOne

/-!
# The seam path of a one bridge braid

The knot of a braid runs along a seam path, so it is primitive on the side of the tube with the
tunnel.

## Main results

* `FloerLinks.Greene.SolidTorusBraid.isSeamPath_braid`: the seam path of the braid.
* `FloerLinks.Greene.SolidTorusBraid.isPrimitiveCurve_braidKnot_fst`: primitivity.
-/

open Set Manifold3 Manifold3.TunnelOne
open scoped Manifold

noncomputable section

namespace FloerLinks.Greene.SolidTorusBraid

open Knot.SphereTunnel (S3)

variable {w : ℕ} {a : ℤ} {n : ℕ}

/-- The segment of the braid is a seam path, with the whole turns of the longitude. -/
theorem isSeamPath_braid (hw : 0 < w) (hn : 0 < n) :
    IsSeamPath (fun t => braidAngle w a n (w * t / (2 * Real.pi)))
      (fun t => (w : ℝ) * t / (2 * Real.pi)) (longitudeTurns w a n) (w : ℤ) where
  continuous_angle := (contDiff_braidAngle (w := w) (a := a) (n := n)).continuous.comp (by fun_prop)
  continuous_turn := by fun_prop
  angle_zero := by
    rw [mul_zero, zero_div, show (0 : ℝ) = ((0 : ℤ) : ℝ) by simp, braidAngle_intCast,
      crossingAngle_zero]
  angle_end := by
    rw [mul_div_cancel_right₀ _ Real.two_pi_pos.ne', show (w : ℝ) = ((w : ℤ) : ℝ) by simp,
      braidAngle_intCast, crossingAngle_last hw hn]
  turn_zero := by simp
  turn_end := by
    rw [mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
    simp
  pos t ht := by
    refine holeFn_braidAngle_pos hw hn ?_ ?_
    · have := ht.1
      positivity
    · rw [div_lt_iff₀ Real.two_pi_pos]
      exact mul_lt_mul_of_pos_left ht.2 (by exact_mod_cast hw)

/-- The knot of the braid runs along its seam path. -/
theorem braidKnot_eq_seam (hw : 0 < w) (hn : 0 < n) {t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi)) :
    braidKnot hw hn a 0 t = surfacePoint (braidAngle w a n (w * t / (2 * Real.pi)))
      (w * t / (2 * Real.pi)) := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  rw [← braidKnot_eq hw hn (div_nonneg (mul_nonneg hw'.le ht.1) Real.two_pi_pos.le)
    ((div_le_iff₀ Real.two_pi_pos).2 (mul_le_mul_of_nonneg_left ht.2 hw'.le))]
  congr 1
  field_simp

/-- **The knot of a braid is primitive on the side of the tube with the tunnel.** -/
theorem isPrimitiveCurve_braidKnot_fst (hw : 0 < w) (hn : 0 < n) :
    IsPrimitiveCurve sideOne (braidKnot hw hn a) :=
  isPrimitiveCurve_sideOne (isSeamPath_braid hw hn) fun _ ht => braidKnot_eq_seam hw hn ht

end FloerLinks.Greene.SolidTorusBraid

end
