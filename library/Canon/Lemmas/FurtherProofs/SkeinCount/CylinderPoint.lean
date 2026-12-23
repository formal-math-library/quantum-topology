/-
Cylindrical coordinates of the thickened annulus.
-/
import Canon.Braid.Closure
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Cylindrical coordinates

## Main result

* `SkeinCount.eq_of_cyl_eq`: the coordinates of a point of the thickened annulus are unique up to
  the period of the angle.
-/

open Real

namespace SkeinCount

/-- Periodic maps of `ℝ × ℂ` are maps of the thickened annulus. -/
theorem eq_of_cyl_eq {V : Type*} {f : ℝ × ℂ → V} (hf : ∀ t v, f (t + 2 * π, v) = f (t, v))
    {x y : ℝ × ℂ} (h : Braid.ClosedBraid.cyl (1 + sigmoid x.2.im, x.2.re) x.1 =
      Braid.ClosedBraid.cyl (1 + sigmoid y.2.im, y.2.re) y.1) : f x = f y := by
  have hr (v : ℂ) : 0 < 1 + sigmoid v.im := by linarith [sigmoid_pos v.im]
  have h0 : (1 + sigmoid x.2.im) * cos x.1 = (1 + sigmoid y.2.im) * cos y.1 :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h1 : (1 + sigmoid x.2.im) * sin x.1 = (1 + sigmoid y.2.im) * sin y.1 :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  have h2 : x.2.re = y.2.re := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  have h3 : 1 + sigmoid x.2.im = 1 + sigmoid y.2.im := by
    rw [← pow_left_inj₀ (hr _).le (hr _).le two_ne_zero]
    linear_combination ((1 + sigmoid x.2.im) * cos x.1 + (1 + sigmoid y.2.im) * cos y.1) * h0 +
      ((1 + sigmoid x.2.im) * sin x.1 + (1 + sigmoid y.2.im) * sin y.1) * h1 -
      (1 + sigmoid x.2.im) ^ 2 * cos_sq_add_sin_sq x.1 +
      (1 + sigmoid y.2.im) ^ 2 * cos_sq_add_sin_sq y.1
  rw [h3] at h0 h1
  obtain ⟨k, hk⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.1 (Angle.cos_sin_inj
    (mul_left_cancel₀ (hr _).ne' h0) (mul_left_cancel₀ (hr _).ne' h1))
  have hv : x.2 = y.2 := Complex.ext h2 (sigmoid_injective (add_left_cancel h3))
  have hp : Function.Periodic (fun t => f (t, y.2)) (2 * π) := fun t => hf t y.2
  have h4 := hp.int_mul k y.1
  have h5 : x = (y.1 + k * (2 * π), y.2) := Prod.ext (by linarith) hv
  rw [h5]
  exact h4

end SkeinCount
