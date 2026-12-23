/-
An explicit smooth family of closed curves from the figure-eight curve to its mirror image.
-/
import Canon.Lemmas.Knot.FigureEightCurve

/-!
# The twist of the figure-eight curve into its mirror image

The figure-eight curve `t ↦ ((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t, sin 4t)` lies in a solid
torus around the vertical axis: in cylindrical coordinates its distance to the axis and its height
are `(2 + ρ, ζ)` with `(ρ, ζ) = (cos 2t, sin 4t)`, a point of the disc of radius `√2`, while its
angle is `3t`.  Rotating every cross-section of the solid torus by the same angle `πu` moves the
curve through embedded closed curves, and for `u = 1` gives the curve with `(ρ, ζ)` replaced by
`(-ρ, -ζ)`; up to the shift `t ↦ t + π/2` of the parameter and a rotation about the axis, this is
the mirror image of the figure-eight curve in the plane `z = 0`.  Undoing the shift and the
rotation along the way gives the family

`figureEightTwist u t = ((2 + ρ) cos 3t, (2 + ρ) sin 3t, ζ)`,
`(ρ, ζ) = (cos πu · a - sin πu · b, sin πu · a + cos πu · b)`,
`(a, b) = (cos (2t - πu), sin (4t - 2πu))`,

which is the figure-eight curve for `u = 0` and its mirror image for `u = 1`.  This file proves
that every member of the family is a smooth closed curve with nowhere vanishing velocity that is
injective modulo its period `2π`, and that the family is jointly smooth.
-/

open scoped ContDiff

noncomputable section

namespace Knot

/-- The radial offset `ρ` of the twist family: the distance to the vertical axis of the point of
parameter `t` of the curve of parameter `u` is `2 + ρ`. -/
def figureEightTwistRadial (u t : ℝ) : ℝ :=
  Real.cos (Real.pi * u) * Real.cos (2 * t - Real.pi * u)
    - Real.sin (Real.pi * u) * Real.sin (4 * t - 2 * Real.pi * u)

/-- The height `ζ` of the twist family. -/
def figureEightTwistHeight (u t : ℝ) : ℝ :=
  Real.sin (Real.pi * u) * Real.cos (2 * t - Real.pi * u)
    + Real.cos (Real.pi * u) * Real.sin (4 * t - 2 * Real.pi * u)

/-- The twist family of the figure-eight curve: the curve of parameter `u` is obtained from the
figure-eight curve by rotating the cross-sections of the solid torus around the vertical axis by
the angle `πu`, rotating the result about the axis by `3πu/2` and shifting the parameter by
`-πu/2`. -/
def figureEightTwist (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 + figureEightTwistRadial u t) * Real.cos (3 * t),
    (2 + figureEightTwistRadial u t) * Real.sin (3 * t), figureEightTwistHeight u t]

/-- The twist family starts at the figure-eight curve. -/
theorem figureEightTwist_zero (t : ℝ) : figureEightTwist 0 t = figureEightCurve t := by
  simp [figureEightTwist, figureEightTwistRadial, figureEightTwistHeight, figureEightCurve]

/-- The twist family ends at the mirror image of the figure-eight curve in the plane `z = 0`. -/
theorem figureEightTwist_one (t : ℝ) :
    figureEightTwist 1 t =
      !₂[figureEightCurve t 0, figureEightCurve t 1, -figureEightCurve t 2] := by
  have h2 : Real.cos (2 * t - Real.pi) = -Real.cos (2 * t) := Real.cos_sub_pi _
  have h4 : Real.sin (4 * t - 2 * Real.pi) = Real.sin (4 * t) := Real.sin_sub_two_pi _
  simp [figureEightTwist, figureEightTwistRadial, figureEightTwistHeight, figureEightCurve, h2,
    h4]

/-- The point `(ρ, ζ)` of the cross-section is the rotation by `πu` of the point
`(cos (2t - πu), sin (4t - 2πu))`: the first coordinate of the inverse rotation. -/
theorem cos_mul_radial_add_sin_mul_height (u t : ℝ) :
    Real.cos (Real.pi * u) * figureEightTwistRadial u t
      + Real.sin (Real.pi * u) * figureEightTwistHeight u t = Real.cos (2 * t - Real.pi * u) := by
  have h := Real.sin_sq_add_cos_sq (Real.pi * u)
  simp only [figureEightTwistRadial, figureEightTwistHeight]
  linear_combination Real.cos (2 * t - Real.pi * u) * h

/-- The second coordinate of the inverse rotation of the point `(ρ, ζ)` of the cross-section. -/
theorem cos_mul_height_sub_sin_mul_radial (u t : ℝ) :
    Real.cos (Real.pi * u) * figureEightTwistHeight u t
      - Real.sin (Real.pi * u) * figureEightTwistRadial u t
        = Real.sin (4 * t - 2 * Real.pi * u) := by
  have h := Real.sin_sq_add_cos_sq (Real.pi * u)
  simp only [figureEightTwistRadial, figureEightTwistHeight]
  linear_combination Real.sin (4 * t - 2 * Real.pi * u) * h

/-- The curves of the twist family stay away from the vertical axis: the radial offset has
absolute value at most `√2`, so the distance `2 + ρ` to the axis is positive. -/
theorem two_add_figureEightTwistRadial_pos (u t : ℝ) : 0 < 2 + figureEightTwistRadial u t := by
  have h1 := cos_mul_radial_add_sin_mul_height u t
  have h2 := cos_mul_height_sub_sin_mul_radial u t
  have h := Real.sin_sq_add_cos_sq (Real.pi * u)
  have ha := Real.cos_sq_le_one (2 * t - Real.pi * u)
  have hb := Real.sin_sq_le_one (4 * t - 2 * Real.pi * u)
  have hsq : figureEightTwistRadial u t ^ 2 + figureEightTwistHeight u t ^ 2
      = Real.cos (2 * t - Real.pi * u) ^ 2 + Real.sin (4 * t - 2 * Real.pi * u) ^ 2 := by
    rw [← h1, ← h2]
    linear_combination (-(figureEightTwistRadial u t ^ 2 + figureEightTwistHeight u t ^ 2)) * h
  nlinarith [sq_nonneg (figureEightTwistHeight u t), sq_nonneg (figureEightTwistRadial u t + 2),
    sq_nonneg (figureEightTwistRadial u t - 2)]

/-- The twist family is jointly smooth in the two parameters. -/
theorem contDiff_figureEightTwist :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => figureEightTwist p.1 p.2 := by
  rw [contDiff_euclidean]
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos (Real.pi * p.1) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin (Real.pi * p.1) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos (2 * p.2 - Real.pi * p.1) :=
    Real.contDiff_cos.comp ((contDiff_const.mul contDiff_snd).sub (contDiff_const.mul contDiff_fst))
  have hb : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin (4 * p.2 - 2 * Real.pi * p.1) :=
    Real.contDiff_sin.comp ((contDiff_const.mul contDiff_snd).sub (contDiff_const.mul contDiff_fst))
  have hρ : ContDiff ℝ ∞ fun p : ℝ × ℝ => figureEightTwistRadial p.1 p.2 :=
    (hc.mul ha).sub (hs.mul hb)
  have hζ : ContDiff ℝ ∞ fun p : ℝ × ℝ => figureEightTwistHeight p.1 p.2 :=
    (hs.mul ha).add (hc.mul hb)
  have c3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos (3 * p.2) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)
  have s3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin (3 * p.2) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)
  intro i
  fin_cases i
  · exact (contDiff_const.add hρ).mul c3
  · exact (contDiff_const.add hρ).mul s3
  · exact hζ

/-- Every curve of the twist family has period `2π`. -/
theorem periodic_figureEightTwist (u : ℝ) :
    Function.Periodic (figureEightTwist u) (2 * Real.pi) := by
  intro t
  have h2 : 2 * (t + 2 * Real.pi) - Real.pi * u
      = 2 * t - Real.pi * u + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
  have h3 : 3 * (t + 2 * Real.pi) = 3 * t + (3 : ℕ) * (2 * Real.pi) := by push_cast; ring
  have h4 : 4 * (t + 2 * Real.pi) - 2 * Real.pi * u
      = 4 * t - 2 * Real.pi * u + (4 : ℕ) * (2 * Real.pi) := by push_cast; ring
  simp only [figureEightTwist, figureEightTwistRadial, figureEightTwistHeight, h2, h3, h4,
    Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- The derivative of `s ↦ cos (a s - c)`. -/
theorem hasDerivAt_cos_mul_sub (a c t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.cos (a * s - c)) (-(a * Real.sin (a * t - c))) t := by
  have h := (Real.hasDerivAt_cos (a * t - c)).comp t (((hasDerivAt_id t).const_mul a).sub_const c)
  have e : -Real.sin (a * t - c) * (a * 1) = -(a * Real.sin (a * t - c)) := by ring
  rw [e] at h
  exact h

/-- The derivative of `s ↦ sin (a s - c)`. -/
theorem hasDerivAt_sin_mul_sub (a c t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sin (a * s - c)) (a * Real.cos (a * t - c)) t := by
  have h := (Real.hasDerivAt_sin (a * t - c)).comp t (((hasDerivAt_id t).const_mul a).sub_const c)
  have e : Real.cos (a * t - c) * (a * 1) = a * Real.cos (a * t - c) := by ring
  rw [e] at h
  exact h

/-- The derivative of the radial offset of the twist family with respect to the parameter of the
curve. -/
theorem hasDerivAt_figureEightTwistRadial (u t : ℝ) :
    HasDerivAt (figureEightTwistRadial u)
      (Real.cos (Real.pi * u) * (-(2 * Real.sin (2 * t - Real.pi * u)))
        - Real.sin (Real.pi * u) * (4 * Real.cos (4 * t - 2 * Real.pi * u))) t :=
  ((hasDerivAt_cos_mul_sub 2 (Real.pi * u) t).const_mul _).sub
    ((hasDerivAt_sin_mul_sub 4 (2 * Real.pi * u) t).const_mul _)

/-- The derivative of the height of the twist family with respect to the parameter of the
curve. -/
theorem hasDerivAt_figureEightTwistHeight (u t : ℝ) :
    HasDerivAt (figureEightTwistHeight u)
      (Real.sin (Real.pi * u) * (-(2 * Real.sin (2 * t - Real.pi * u)))
        + Real.cos (Real.pi * u) * (4 * Real.cos (4 * t - 2 * Real.pi * u))) t :=
  ((hasDerivAt_cos_mul_sub 2 (Real.pi * u) t).const_mul _).add
    ((hasDerivAt_sin_mul_sub 4 (2 * Real.pi * u) t).const_mul _)

/-- The curves of the twist family are differentiable, and the horizontal part of the velocity is
that of a curve with angle `3t` and distance `2 + ρ` to the axis, whose rate of change is `r'`. -/
theorem hasDerivAt_figureEightTwist_planar (u t : ℝ) :
    ∃ (r' : ℝ) (v : EuclideanSpace ℝ (Fin 3)), HasDerivAt (figureEightTwist u) v t ∧
      v 0 = r' * Real.cos (3 * t)
        + (2 + figureEightTwistRadial u t) * (-(3 * Real.sin (3 * t))) ∧
      v 1 = r' * Real.sin (3 * t)
        + (2 + figureEightTwistRadial u t) * (3 * Real.cos (3 * t)) := by
  have hρ := hasDerivAt_figureEightTwistRadial u t
  have hζ := hasDerivAt_figureEightTwistHeight u t
  refine ⟨Real.cos (Real.pi * u) * (-(2 * Real.sin (2 * t - Real.pi * u)))
      - Real.sin (Real.pi * u) * (4 * Real.cos (4 * t - 2 * Real.pi * u)),
    !₂[(Real.cos (Real.pi * u) * (-(2 * Real.sin (2 * t - Real.pi * u)))
        - Real.sin (Real.pi * u) * (4 * Real.cos (4 * t - 2 * Real.pi * u))) * Real.cos (3 * t)
        + (2 + figureEightTwistRadial u t) * (-(3 * Real.sin (3 * t))),
      (Real.cos (Real.pi * u) * (-(2 * Real.sin (2 * t - Real.pi * u)))
        - Real.sin (Real.pi * u) * (4 * Real.cos (4 * t - 2 * Real.pi * u))) * Real.sin (3 * t)
        + (2 + figureEightTwistRadial u t) * (3 * Real.cos (3 * t)),
      Real.sin (Real.pi * u) * (-(2 * Real.sin (2 * t - Real.pi * u)))
        + Real.cos (Real.pi * u) * (4 * Real.cos (4 * t - 2 * Real.pi * u))], ?_, rfl, rfl⟩
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (hρ.const_add 2).mul (hasDerivAt_cos_mul 3 t)
  · exact (hρ.const_add 2).mul (hasDerivAt_sin_mul 3 t)
  · exact hζ

/-- The velocity of every curve of the twist family vanishes nowhere: the curve turns around the
vertical axis at a positive distance from it. -/
theorem deriv_figureEightTwist_ne_zero (u t : ℝ) : deriv (figureEightTwist u) t ≠ 0 := by
  obtain ⟨r', v, hv, h0, h1⟩ := hasDerivAt_figureEightTwist_planar u t
  rw [hv.deriv]
  intro h
  have hpos := two_add_figureEightTwistRadial_pos u t
  have e0 : v 0 = 0 := by rw [h]; rfl
  have e1 : v 1 = 0 := by rw [h]; rfl
  rw [h0] at e0
  rw [h1] at e1
  have hcs := Real.sin_sq_add_cos_sq (3 * t)
  have key : r' ^ 2 + 9 * (2 + figureEightTwistRadial u t) ^ 2 = 0 := by
    linear_combination (r' * Real.cos (3 * t) + (2 + figureEightTwistRadial u t)
      * (-(3 * Real.sin (3 * t))) ) * e0 + (r' * Real.sin (3 * t)
      + (2 + figureEightTwistRadial u t) * (3 * Real.cos (3 * t))) * e1
      - (r' ^ 2 + 9 * (2 + figureEightTwistRadial u t) ^ 2) * hcs
  nlinarith [sq_nonneg r', sq_pos_of_pos hpos]

/-- Every curve of the twist family is injective modulo its period: two parameters with the same
image have the same angle `3t` modulo `2π` and the same point `(ρ, ζ)` in the cross-section, hence,
after undoing the rotation of the cross-section, the shifted parameters have the same image on
the figure-eight curve. -/
theorem figureEightTwist_injective (u : ℝ) {s t : ℝ}
    (h : figureEightTwist u s = figureEightTwist u t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : (2 + figureEightTwistRadial u s) * Real.cos (3 * s)
      = (2 + figureEightTwistRadial u t) * Real.cos (3 * t) := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (2 + figureEightTwistRadial u s) * Real.sin (3 * s)
      = (2 + figureEightTwistRadial u t) * Real.sin (3 * t) := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : figureEightTwistHeight u s = figureEightTwistHeight u t :=
    congrFun (congrArg WithLp.ofLp h) 2
  have hps := two_add_figureEightTwistRadial_pos u s
  have hpt := two_add_figureEightTwistRadial_pos u t
  have hsq : (2 + figureEightTwistRadial u s) ^ 2 = (2 + figureEightTwistRadial u t) ^ 2 := by
    have e1 : (2 + figureEightTwistRadial u s) ^ 2
        = ((2 + figureEightTwistRadial u s) * Real.cos (3 * s)) ^ 2
          + ((2 + figureEightTwistRadial u s) * Real.sin (3 * s)) ^ 2 := by
      have := Real.sin_sq_add_cos_sq (3 * s); nlinarith
    have e2 : (2 + figureEightTwistRadial u t) ^ 2
        = ((2 + figureEightTwistRadial u t) * Real.cos (3 * t)) ^ 2
          + ((2 + figureEightTwistRadial u t) * Real.sin (3 * t)) ^ 2 := by
      have := Real.sin_sq_add_cos_sq (3 * t); nlinarith
    rw [e1, e2, h0, h1]
  have hr : 2 + figureEightTwistRadial u s = 2 + figureEightTwistRadial u t := by nlinarith
  rw [hr] at h0 h1
  have hc3 : Real.cos (3 * s) = Real.cos (3 * t) := mul_left_cancel₀ hpt.ne' h0
  have hs3 : Real.sin (3 * s) = Real.sin (3 * t) := mul_left_cancel₀ hpt.ne' h1
  have hρ : figureEightTwistRadial u s = figureEightTwistRadial u t := by linarith
  -- undo the rotation of the cross-section
  have ha : Real.cos (2 * s - Real.pi * u) = Real.cos (2 * t - Real.pi * u) := by
    rw [← cos_mul_radial_add_sin_mul_height u s, ← cos_mul_radial_add_sin_mul_height u t, hρ, h2]
  have hb : Real.sin (4 * s - 2 * Real.pi * u) = Real.sin (4 * t - 2 * Real.pi * u) := by
    rw [← cos_mul_height_sub_sin_mul_radial u s, ← cos_mul_height_sub_sin_mul_radial u t, hρ, h2]
  obtain ⟨a, ha3⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq hc3 hs3
  -- the shifted parameters have the same image on the figure-eight curve
  have h3 : 3 * (s - Real.pi * u / 2) = 3 * (t - Real.pi * u / 2) + a * (2 * Real.pi) := by
    linarith
  have e2s : 2 * (s - Real.pi * u / 2) = 2 * s - Real.pi * u := by ring
  have e2t : 2 * (t - Real.pi * u / 2) = 2 * t - Real.pi * u := by ring
  have e4s : 4 * (s - Real.pi * u / 2) = 4 * s - 2 * Real.pi * u := by ring
  have e4t : 4 * (t - Real.pi * u / 2) = 4 * t - 2 * Real.pi * u := by ring
  have hfig : figureEightCurve (s - Real.pi * u / 2) = figureEightCurve (t - Real.pi * u / 2) := by
    simp only [figureEightCurve, e2s, e2t, e4s, e4t, h3, Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi, ha, hb]
  obtain ⟨k, hk⟩ := figureEightCurve_injective hfig
  exact ⟨k, by linarith⟩

end Knot
