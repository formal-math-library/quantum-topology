/-
A closed curve on the flat torus that halts at one moment.
-/
import Canon.Lemmas.Goldman.Torus.Curves
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A closed curve that halts

The longitude of the flat torus, run so that it stands still at the parameter `1`.  It has no double
point and does not meet a parallel line, but it is not an immersion.

* `Goldman.Torus.halting`: the curve, by its lift `t ↦ (0, (t - sin t) / 2π)`.
* `Goldman.Torus.circleVelocity_halting`, `Goldman.Torus.injective_halting`,
  `Goldman.Torus.halting_ne_line`: its properties.
-/

open scoped Manifold ContDiff
open Manifold Set Real

noncomputable section

namespace Goldman.Torus

/-- The longitude, run with a halt at the parameter `1`. -/
def halting : Lift where
  toFun t := !₂[0, (t - sin t) / (2 * π)]
  smooth := contDiff_piLp' 2 fun i => by
    fin_cases i
    · exact contDiff_const
    · exact (contDiff_id.sub contDiff_sin).div_const _
  periodic t k := by
    refine FlatTorus.proj_eq_proj_iff.2 fun i => ?_
    fin_cases i
    · exact ⟨0, by simp⟩
    · refine ⟨-k, ?_⟩
      simp [sin_add_int_mul_two_pi]
      field_simp
      ring

/-- The curve stands still at the parameter `1`. -/
theorem circleVelocity_halting : circleVelocity halting.curve 1 = 0 := by
  rw [← Circle.exp_zero, halting.circleVelocity_curve (v := 0)]
  refine (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt (0 : ℝ)
    (f' := (0 : Fin 2 → ℝ)) (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  · exact hasDerivAt_const _ _
  · simpa using ((hasDerivAt_id (0 : ℝ)).sub (hasDerivAt_sin 0)).div_const (2 * π)

/-- The curve has no double point. -/
theorem injective_halting : Function.Injective halting.curve := by
  have hmono : StrictMono fun x : ℝ => x - sin x := fun x y hxy => by
    have h0 : 0 < (y - x) / 2 := by linarith
    have h1 : |sin ((y - x) / 2)| < (y - x) / 2 := (abs_sin_lt_abs h0.ne').trans_eq (abs_of_pos h0)
    have h2 : sin y - sin x ≤ 2 * |sin ((y - x) / 2)| := by
      rw [sin_sub_sin, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) two_pos.le
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    show x - sin x < y - sin y
    linarith
  intro s t h
  obtain ⟨a, rfl⟩ := Circle.exp_surjective s
  obtain ⟨b, rfl⟩ := Circle.exp_surjective t
  rw [Lift.curve_exp, Lift.curve_exp, FlatTorus.proj_eq_proj_iff] at h
  obtain ⟨k, hk⟩ := h 1
  replace hk : (b - sin b) / (2 * π) - (a - sin a) / (2 * π) = k := hk
  refine (Circle.exp_eq_exp.2 ⟨k, hmono.injective ?_⟩).symm
  show b - sin b = a + k * (2 * π) - sin (a + k * (2 * π))
  rw [sin_add_int_mul_two_pi]
  field_simp at hk
  linarith

/-- The curve does not meet a parallel line. -/
theorem halting_ne_line (s t : Circle) :
    halting.curve s ≠ (line 0 1 (!₂[1 / 2, 0])).curve t := by
  intro h
  obtain ⟨a, rfl⟩ := Circle.exp_surjective s
  obtain ⟨b, rfl⟩ := Circle.exp_surjective t
  rw [Lift.curve_exp, Lift.curve_exp, FlatTorus.proj_eq_proj_iff] at h
  obtain ⟨k, hk⟩ := h 0
  simp [halting, line, vec] at hk
  have h2 : ((1 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_injective h2
  omega

end Goldman.Torus
