/-
Explicit solid tori around the round circle of Euclidean 3-space and around a great circle of the
3-sphere.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Standard tubes

Two explicit continuous injective maps of the solid torus `Circle × D²` (`D²` the closed unit disc
of `ℂ`):

* `Knot.standardTube` into Euclidean `3`-space, whose core circle is the round circle
  `t ↦ (cos t, sin t, 0)`;
* `Knot.sphereTube` into the unit sphere of Euclidean `4`-space, whose core circle is the great
  circle `t ↦ (cos t, sin t, 0, 0)`.

They serve as examples of tubes; the file does not depend on any definition of the library.
-/

open Set

namespace Knot

/-- The real part of a point of the closed unit disc lies between `-1` and `1`. -/
theorem closedBall_re_bounds (w : Metric.closedBall (0 : ℂ) 1) :
    -1 ≤ (w : ℂ).re ∧ (w : ℂ).re ≤ 1 := by
  have h1 : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
  have h2 : |(w : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans h1
  exact abs_le.1 h2

/-- The imaginary part of a point of the closed unit disc lies between `-1` and `1`. -/
theorem closedBall_im_bounds (w : Metric.closedBall (0 : ℂ) 1) :
    -1 ≤ (w : ℂ).im ∧ (w : ℂ).im ≤ 1 := by
  have h1 : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
  have h2 : |(w : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans h1
  exact abs_le.1 h2

/-- A point `w` of the closed unit disc has `(Re w)² + (Im w)² ≤ 1`. -/
theorem closedBall_re_sq_add_im_sq_le (w : Metric.closedBall (0 : ℂ) 1) :
    (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 ≤ 1 := by
  have h1 : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
  have h2 : ‖(w : ℂ)‖ ^ 2 = (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  nlinarith [norm_nonneg (w : ℂ)]

/-- A point `z` of the unit circle has `(Re z)² + (Im z)² = 1`. -/
theorem circle_re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := z.normSq_coe
  rw [Complex.normSq_apply] at h
  nlinarith [h]

/-- The real and imaginary parts of a point of the unit circle are the cosine and the sine of
its argument. -/
theorem circle_re_im_eq_cos_sin_arg (z : Circle) :
    (z : ℂ).re = Real.cos (Complex.arg z) ∧ (z : ℂ).im = Real.sin (Complex.arg z) := by
  have hz : (z : ℂ) = Complex.exp (Complex.arg z * Complex.I) := by
    have := Circle.exp_arg z
    rw [← Circle.coe_exp, this]
  constructor
  · conv_lhs => rw [hz]
    rw [Complex.exp_ofReal_mul_I_re]
  · conv_lhs => rw [hz]
    rw [Complex.exp_ofReal_mul_I_im]

/-- The standard tube around the round circle of the plane `x₂ = 0` in Euclidean `3`-space: the
point `(z, w)` of the solid torus goes to the point at distance `1 + Re w / 2` from the axis, in
the direction of `z`, at height `Im w / 2`. -/
noncomputable def standardTube (p : Circle × Metric.closedBall (0 : ℂ) 1) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 + (p.2 : ℂ).re / 2) * (p.1 : ℂ).re, (1 + (p.2 : ℂ).re / 2) * (p.1 : ℂ).im,
    (p.2 : ℂ).im / 2]

/-- The standard tube is continuous. -/
theorem continuous_standardTube : Continuous standardTube := by
  unfold standardTube
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The standard tube is injective. -/
theorem injective_standardTube : Function.Injective standardTube := by
  rintro ⟨z, w⟩ ⟨z', w'⟩ h
  have h0 : (1 + (w : ℂ).re / 2) * (z : ℂ).re = (1 + (w' : ℂ).re / 2) * (z' : ℂ).re := by
    simpa [standardTube] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h1 : (1 + (w : ℂ).re / 2) * (z : ℂ).im = (1 + (w' : ℂ).re / 2) * (z' : ℂ).im := by
    simpa [standardTube] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 : (w : ℂ).im / 2 = (w' : ℂ).im / 2 := by
    simpa [standardTube] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  have hz := circle_re_sq_add_im_sq z
  have hz' := circle_re_sq_add_im_sq z'
  obtain ⟨hw1, hw2⟩ := closedBall_re_bounds w
  obtain ⟨hw1', hw2'⟩ := closedBall_re_bounds w'
  have hr : 0 < 1 + (w : ℂ).re / 2 := by linarith
  have hr' : 0 < 1 + (w' : ℂ).re / 2 := by linarith
  have hsq : (1 + (w : ℂ).re / 2) ^ 2 = (1 + (w' : ℂ).re / 2) ^ 2 := by
    have e1 : (1 + (w : ℂ).re / 2) ^ 2 =
        ((1 + (w : ℂ).re / 2) * (z : ℂ).re) ^ 2 + ((1 + (w : ℂ).re / 2) * (z : ℂ).im) ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, hz, mul_one]
    have e2 : (1 + (w' : ℂ).re / 2) ^ 2 =
        ((1 + (w' : ℂ).re / 2) * (z' : ℂ).re) ^ 2 + ((1 + (w' : ℂ).re / 2) * (z' : ℂ).im) ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, hz', mul_one]
    rw [e1, e2, h0, h1]
  have hreq : 1 + (w : ℂ).re / 2 = 1 + (w' : ℂ).re / 2 := by
    nlinarith [hsq, hr, hr']
  have hwre : (w : ℂ).re = (w' : ℂ).re := by linarith
  have hwim : (w : ℂ).im = (w' : ℂ).im := by linarith
  rw [hreq] at h0 h1
  have hzre : (z : ℂ).re = (z' : ℂ).re := mul_left_cancel₀ hr'.ne' h0
  have hzim : (z : ℂ).im = (z' : ℂ).im := mul_left_cancel₀ hr'.ne' h1
  have e1 : z = z' := Circle.ext (Complex.ext hzre hzim)
  have e2 : w = w' := Subtype.ext (Complex.ext hwre hwim)
  rw [e1, e2]

/-- The standard tube maps the core circle of the solid torus onto the round circle
`t ↦ (cos t, sin t, 0)`. -/
theorem standardTube_image_core :
    standardTube '' {p | (p.2 : ℂ) = 0} =
      Set.range fun t : ℝ => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3)) := by
  ext x
  constructor
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    have hw' : (w : ℂ) = 0 := hw
    obtain ⟨hre, him⟩ := circle_re_im_eq_cos_sin_arg z
    exact ⟨Complex.arg z, by simp [standardTube, hw', hre, him]⟩
  · rintro ⟨t, rfl⟩
    refine ⟨(Circle.exp t, ⟨0, by simp⟩), rfl, ?_⟩
    simp [standardTube, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The radius of the circle of latitude through the point `w` of the disc in the standard tube
of the great circle: `√(1 - |w|² / 4)`. -/
noncomputable def tubeRadius (w : Metric.closedBall (0 : ℂ) 1) : ℝ :=
  Real.sqrt (1 - ((w : ℂ).re ^ 2 + (w : ℂ).im ^ 2) / 4)

/-- The square of `tubeRadius w` is `1 - |w|² / 4`. -/
theorem tubeRadius_sq (w : Metric.closedBall (0 : ℂ) 1) :
    tubeRadius w ^ 2 = 1 - ((w : ℂ).re ^ 2 + (w : ℂ).im ^ 2) / 4 := by
  unfold tubeRadius
  rw [Real.sq_sqrt]
  have := closedBall_re_sq_add_im_sq_le w
  linarith

/-- `tubeRadius w` is positive. -/
theorem tubeRadius_pos (w : Metric.closedBall (0 : ℂ) 1) : 0 < tubeRadius w := by
  unfold tubeRadius
  apply Real.sqrt_pos.2
  have := closedBall_re_sq_add_im_sq_le w
  exact sub_pos.2 ((div_lt_iff₀ zero_lt_four).2 (this.trans_lt (by norm_num)))

/-- The standard tube around the great circle `{x₂ = x₃ = 0}` of the unit sphere of Euclidean
`4`-space: the point `(z, w)` of the solid torus goes to `(r z, w / 2)` in `ℂ × ℂ = ℝ⁴`, where
`r = √(1 - |w|² / 4)`. -/
noncomputable def sphereTube (p : Circle × Metric.closedBall (0 : ℂ) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[tubeRadius p.2 * (p.1 : ℂ).re, tubeRadius p.2 * (p.1 : ℂ).im, (p.2 : ℂ).re / 2,
      (p.2 : ℂ).im / 2], by
    rw [mem_sphere_zero_iff_norm]
    have h : ‖(!₂[tubeRadius p.2 * (p.1 : ℂ).re, tubeRadius p.2 * (p.1 : ℂ).im, (p.2 : ℂ).re / 2,
      (p.2 : ℂ).im / 2] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs]
      have h1 := tubeRadius_sq p.2
      have h2 := circle_re_sq_add_im_sq p.1
      simp
      nlinarith [h1, h2]
    have h0 := norm_nonneg (!₂[tubeRadius p.2 * (p.1 : ℂ).re, tubeRadius p.2 * (p.1 : ℂ).im,
      (p.2 : ℂ).re / 2, (p.2 : ℂ).im / 2] : EuclideanSpace ℝ (Fin 4))
    nlinarith [h, h0]⟩

/-- The standard tube in the sphere is continuous. -/
theorem continuous_sphereTube : Continuous sphereTube := by
  unfold sphereTube
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  unfold tubeRadius
  fin_cases i <;> simp <;> fun_prop

/-- The standard tube in the sphere is injective. -/
theorem injective_sphereTube : Function.Injective sphereTube := by
  rintro ⟨z, w⟩ ⟨z', w'⟩ h
  have h' := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    (x : EuclideanSpace ℝ (Fin 4))) h
  have h0 : tubeRadius w * (z : ℂ).re = tubeRadius w' * (z' : ℂ).re := by
    simpa [sphereTube] using congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h'
  have h1 : tubeRadius w * (z : ℂ).im = tubeRadius w' * (z' : ℂ).im := by
    simpa [sphereTube] using congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) h'
  have h2 : (w : ℂ).re / 2 = (w' : ℂ).re / 2 := by
    simpa [sphereTube] using congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h'
  have h3 : (w : ℂ).im / 2 = (w' : ℂ).im / 2 := by
    simpa [sphereTube] using congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) h'
  have e2 : w = w' := Subtype.ext (Complex.ext (by linarith) (by linarith))
  subst e2
  have hr := tubeRadius_pos w
  have hzre : (z : ℂ).re = (z' : ℂ).re := mul_left_cancel₀ hr.ne' h0
  have hzim : (z : ℂ).im = (z' : ℂ).im := mul_left_cancel₀ hr.ne' h1
  have e1 : z = z' := Circle.ext (Complex.ext hzre hzim)
  rw [e1]

/-- The standard tube in the sphere maps the core circle of the solid torus onto the great circle
`t ↦ (cos t, sin t, 0, 0)`. -/
theorem coe_sphereTube_image_core :
    (fun p => (sphereTube p : EuclideanSpace ℝ (Fin 4))) '' {p | (p.2 : ℂ) = 0} =
      Set.range fun t : ℝ => (!₂[Real.cos t, Real.sin t, 0, 0] : EuclideanSpace ℝ (Fin 4)) := by
  ext x
  constructor
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    have hw' : (w : ℂ) = 0 := hw
    obtain ⟨hre, him⟩ := circle_re_im_eq_cos_sin_arg z
    exact ⟨Complex.arg z, by simp [sphereTube, tubeRadius, hw', hre, him]⟩
  · rintro ⟨t, rfl⟩
    refine ⟨(Circle.exp t, ⟨0, by simp⟩), rfl, ?_⟩
    simp [sphereTube, tubeRadius, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

end Knot
