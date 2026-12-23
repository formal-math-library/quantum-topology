/-
The crossings of the plane projection of the trefoil curve and their signs.
-/
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Knot.TrefoilProjection

/-!
# The crossings of the trefoil curve

The curve `Knot.trefoilCurve`, `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)`, is
projected to the plane `z = 0`.  This file restates, for the curve in `EuclideanSpace ℝ (Fin 3)`,
the facts about the double points of the projection proved for plain real functions in
`Canon.Lemmas.Knot.TrefoilProjection`.

## Main results

* `Knot.trefoilCurve_crossing_det`: at every crossing the velocity of the upper branch followed by
  the velocity of the lower branch is a negatively oriented pair: every crossing is negative.
* `Knot.trefoilCurve_pi_div_six`, `Knot.trefoilCurve_seven_pi_div_six`: one of the crossings, with
  its upper and its lower point.
-/

noncomputable section

namespace Knot

/-- The first coordinate of the velocity of the trefoil curve. -/
theorem deriv_trefoilCurve_apply_zero (t : ℝ) :
    deriv trefoilCurve t 0 = TrefoilProjection.dx t := by
  rw [(hasDerivAt_trefoilCurve t).deriv]
  show -(3 * Real.sin (3 * t)) * Real.cos (2 * t)
        + (2 + Real.cos (3 * t)) * (-(2 * Real.sin (2 * t))) = _
  simp only [TrefoilProjection.dx]
  ring

/-- The second coordinate of the velocity of the trefoil curve. -/
theorem deriv_trefoilCurve_apply_one (t : ℝ) :
    deriv trefoilCurve t 1 = TrefoilProjection.dy t := by
  rw [(hasDerivAt_trefoilCurve t).deriv]
  show -(3 * Real.sin (3 * t)) * Real.sin (2 * t)
        + (2 + Real.cos (3 * t)) * (2 * Real.cos (2 * t)) = _
  simp only [TrefoilProjection.dy]
  ring

/-- Every crossing of the projection of the trefoil curve to the plane `z = 0` is negative: if
the parameters `s` and `t` have the same projection and `s` lies above `t`, then the velocity at
`s` followed by the velocity at `t` is a negatively oriented pair of directions of the plane; the
determinant of their horizontal parts is `-24`. -/
theorem trefoilCurve_crossing_det {s t : ℝ} (hx : trefoilCurve s 0 = trefoilCurve t 0)
    (hy : trefoilCurve s 1 = trefoilCurve t 1) (hz : trefoilCurve t 2 < trefoilCurve s 2) :
    deriv trefoilCurve s 0 * deriv trefoilCurve t 1
      - deriv trefoilCurve s 1 * deriv trefoilCurve t 0 = -24 := by
  have hx' : TrefoilProjection.x s = TrefoilProjection.x t := hx
  have hy' : TrefoilProjection.y s = TrefoilProjection.y t := hy
  have hz' : TrefoilProjection.z t < TrefoilProjection.z s := hz
  simp only [deriv_trefoilCurve_apply_zero, deriv_trefoilCurve_apply_one]
  rcases (TrefoilProjection.same_projection_iff s t).1 ⟨hx', hy'⟩ with ⟨k, hk⟩ | ⟨h0, k, hk⟩
  · exfalso
    have hs : s = t + k * (2 * Real.pi) := by linarith
    have : TrefoilProjection.z s = TrefoilProjection.z t := by
      rw [hs]
      exact (TrefoilProjection.z_periodic.int_mul k) t
    linarith
  · have hs : s = t + Real.pi + k * (2 * Real.pi) := by linarith
    have hzs : TrefoilProjection.z s = -TrefoilProjection.z t := by
      rw [hs, TrefoilProjection.z_add_pi]
    have hzt : TrefoilProjection.z t = -1 := by
      rcases TrefoilProjection.height_of_cos_eq_zero h0 with h | h
      · rw [hzs, h] at hz'
        norm_num at hz'
      · exact h
    have hdet := TrefoilProjection.det_velocity_of_double_point h0 hk
    rw [hzt] at hdet
    linarith

/-- The trefoil curve at `t = π / 6`: the upper point of a crossing. -/
theorem trefoilCurve_pi_div_six : trefoilCurve (Real.pi / 6) = !₂[1, √3, 1] := by
  have h3 : 3 * (Real.pi / 6) = Real.pi / 2 := by ring
  have h2 : 2 * (Real.pi / 6) = Real.pi / 3 := by ring
  ext i
  fin_cases i
  · show (2 + Real.cos (3 * (Real.pi / 6))) * Real.cos (2 * (Real.pi / 6)) = 1
    rw [h3, h2, Real.cos_pi_div_two, Real.cos_pi_div_three]
    norm_num
  · show (2 + Real.cos (3 * (Real.pi / 6))) * Real.sin (2 * (Real.pi / 6)) = √3
    rw [h3, h2, Real.cos_pi_div_two, Real.sin_pi_div_three]
    ring
  · show Real.sin (3 * (Real.pi / 6)) = 1
    rw [h3, Real.sin_pi_div_two]

/-- The trefoil curve at `t = 7π / 6`: the lower point of the same crossing. -/
theorem trefoilCurve_seven_pi_div_six : trefoilCurve (7 * Real.pi / 6) = !₂[1, √3, -1] := by
  have h3 : 3 * (7 * Real.pi / 6) = Real.pi / 2 + Real.pi + (1 : ℕ) * (2 * Real.pi) := by
    push_cast
    ring
  have h2 : 2 * (7 * Real.pi / 6) = Real.pi / 3 + (1 : ℕ) * (2 * Real.pi) := by
    push_cast
    ring
  ext i
  fin_cases i
  · show (2 + Real.cos (3 * (7 * Real.pi / 6))) * Real.cos (2 * (7 * Real.pi / 6)) = 1
    rw [h3, h2, Real.cos_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi,
      Real.cos_pi_div_two, Real.cos_pi_div_three]
    norm_num
  · show (2 + Real.cos (3 * (7 * Real.pi / 6))) * Real.sin (2 * (7 * Real.pi / 6)) = √3
    rw [h3, h2, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_add_pi,
      Real.cos_pi_div_two, Real.sin_pi_div_three]
    ring
  · show Real.sin (3 * (7 * Real.pi / 6)) = -1
    rw [h3, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]

end Knot
