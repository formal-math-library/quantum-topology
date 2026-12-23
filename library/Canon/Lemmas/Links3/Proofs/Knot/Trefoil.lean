import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Knot.Standard
import Canon.Lemmas.Knot.CurveFamily
import Canon.Other.Proofs.Lemmas.Knot.Trefoil.Curve

/-!
# The trefoil on the three-sphere is the right trefoil

The stereographic image of the curve `ζ ↦ (4/5 ζ², 3/5 ζ³)` and the right trefoil on a torus of
revolution both wind twice round the vertical axis with the same angular speed. The straight line
between the two parametrised curves is an isotopy of knots.

## Main results

* `Published3.Links.isotopicB_rightTrefoil`: isotopy of curves of period `2π`.
* `Published3.Links.trefoilKnot_isIsotopic`: ambient isotopy of curves of period one.
-/

noncomputable section

open Real Set
open scoped ContDiff Manifold

namespace Published3.Links

/-- The distance from the vertical axis along the straight line between the two trefoils. -/
private def radius (u t : ℝ) : ℝ :=
  (1 - u) * (2 + cos (3 * t)) + u * (4 / (5 - 3 * sin (3 * t)))

/-- The height along the straight line between the two trefoils. -/
private def height (u t : ℝ) : ℝ :=
  (1 - u) * -sin (3 * t) + u * (3 * cos (3 * t) / (5 - 3 * sin (3 * t)))

/-- The straight line between the two trefoils. -/
private def trefoilLine (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[radius u t * cos (2 * t), radius u t * sin (2 * t), height u t]

/-- The denominator of the stereographic curve is positive. -/
private theorem denom_pos (t : ℝ) : 0 < 5 - 3 * sin t := by linarith [sin_le_one t]

/-- The curves between the two trefoils stay away from the vertical axis. -/
private theorem radius_pos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) : 0 < radius u t := by
  have h1 : 0 < 2 + cos (3 * t) := by linarith [neg_one_le_cos (3 * t)]
  have h2 : 0 < 4 / (5 - 3 * sin (3 * t)) := div_pos four_pos (denom_pos _)
  rcases hu.1.eq_or_lt with rfl | h
  · simpa [radius] using h1
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu.2) h1.le) (mul_pos h h2)

/-- The distance from the axis depends smoothly on both parameters. -/
private theorem contDiff_radius : ContDiff ℝ ∞ fun p : ℝ × ℝ => radius p.1 p.2 := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => 4 / (5 - 3 * sin (3 * p.2)) :=
    ContDiff.div (by fun_prop) (by fun_prop) fun p => (denom_pos _).ne'
  unfold radius
  fun_prop

/-- The height depends smoothly on both parameters. -/
private theorem contDiff_height : ContDiff ℝ ∞ fun p : ℝ × ℝ => height p.1 p.2 := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => 3 * cos (3 * p.2) / (5 - 3 * sin (3 * p.2)) :=
    ContDiff.div (by fun_prop) (by fun_prop) fun p => (denom_pos _).ne'
  unfold height
  fun_prop

/-- The curves between the two trefoils depend smoothly on both parameters. -/
private theorem contDiff_trefoilLine : ContDiff ℝ ∞ fun p : ℝ × ℝ => trefoilLine p.1 p.2 := by
  have h1 := contDiff_radius
  have h2 := contDiff_height
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp only [trefoilLine] <;> simp <;> fun_prop

/-- Each curve between the two trefoils is injective modulo its period. -/
private theorem trefoilLine_injective {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {s t : ℝ}
    (h : trefoilLine u s = trefoilLine u t) : ∃ k : ℤ, s - t = k * (2 * π) := by
  have h0 : radius u s * cos (2 * s) = radius u t * cos (2 * t) := congrArg (· 0) h
  have h1 : radius u s * sin (2 * s) = radius u t * sin (2 * t) := congrArg (· 1) h
  have h2 : height u s = height u t := congrArg (· 2) h
  have hrs := radius_pos hu s
  have hrt := radius_pos hu t
  have hr : radius u s = radius u t := by
    have e : radius u s ^ 2 = radius u t ^ 2 := by
      linear_combination (radius u s * cos (2 * s) + radius u t * cos (2 * t)) * h0 +
        (radius u s * sin (2 * s) + radius u t * sin (2 * t)) * h1 -
        radius u s ^ 2 * sin_sq_add_cos_sq (2 * s) + radius u t ^ 2 * sin_sq_add_cos_sq (2 * t)
    exact (pow_left_inj₀ hrs.le hrt.le two_ne_zero).1 e
  rw [hr] at h0 h1
  obtain ⟨k, hk⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Angle.cos_sin_inj (mul_left_cancel₀ hrt.ne' h0) (mul_left_cancel₀ hrt.ne' h1))
  rcases k.even_or_odd' with ⟨m, rfl | rfl⟩
  · exact ⟨m, by push_cast at hk; linarith⟩
  -- otherwise the two points lie opposite on the cross section
  exfalso
  have he : 3 * s = 3 * t + π + ((3 * m + 1 : ℤ) : ℝ) * (2 * π) := by push_cast at hk ⊢; linarith
  have hc : cos (3 * s) = -cos (3 * t) := by rw [he, cos_add_int_mul_two_pi, cos_add_pi]
  have hs : sin (3 * s) = -sin (3 * t) := by rw [he, sin_add_int_mul_two_pi, sin_add_pi]
  simp only [radius, height, hc, hs] at hr h2
  have hp := denom_pos (3 * t)
  have hq : 0 < 5 - 3 * -sin (3 * t) := by linarith [neg_one_le_sin (3 * t)]
  have hsc := sin_sq_add_cos_sq (3 * t)
  set S := sin (3 * t)
  set C := cos (3 * t)
  have h1 : 2 * (1 - u) * C * ((5 - 3 * S) * (5 - 3 * -S)) + 24 * u * S = 0 := by
    linear_combination -((5 - 3 * S) * (5 - 3 * -S)) * hr +
      u * (5 - 3 * S) * mul_div_cancel₀ 4 hq.ne' - u * (5 - 3 * -S) * mul_div_cancel₀ 4 hp.ne'
  have h2 : 2 * (1 - u) * S * ((5 - 3 * S) * (5 - 3 * -S)) - 30 * u * C = 0 := by
    linear_combination ((5 - 3 * S) * (5 - 3 * -S)) * h2 -
      u * (5 - 3 * S) * mul_div_cancel₀ (3 * -C) hq.ne' +
      u * (5 - 3 * -S) * mul_div_cancel₀ (3 * C) hp.ne'
  have hu1 : u = 1 := by
    have h3 : (1 - u) * (((5 - 3 * S) * (5 - 3 * -S)) * (30 * C ^ 2 + 24 * S ^ 2)) = 0 := by
      linear_combination 15 * C * h1 + 12 * S * h2
    have h4 : 0 < 30 * C ^ 2 + 24 * S ^ 2 := by nlinarith [sq_nonneg C]
    have := (mul_eq_zero.1 h3).resolve_right (mul_pos (mul_pos hp hq) h4).ne'
    linarith
  subst hu1
  have hS : S = 0 := by linarith
  have hC : C = 0 := by linarith
  rw [hS, hC] at hsc
  norm_num at hsc

/-- Each curve between the two trefoils has a velocity that vanishes nowhere. -/
private theorem deriv_trefoilLine_ne_zero {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    deriv (trefoilLine u) t ≠ 0 := by
  intro h
  have hu' : ContDiff ℝ ∞ fun s : ℝ => (u, s) := by fun_prop
  have hΓ : ContDiff ℝ ∞ (trefoilLine u) := contDiff_trefoilLine.comp hu'
  have hr : ContDiff ℝ ∞ (radius u) := contDiff_radius.comp hu'
  have hd := (hΓ.differentiable (by simp) t).hasDerivAt
  rw [h] at hd
  have hj : ∀ j, HasDerivAt (fun s => trefoilLine u s j) 0 t := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hd
  -- the speed across the axis is the angular speed times the distance from the axis
  have h1 := ((hj 1).mul_const (cos (2 * t))).sub ((hj 0).mul_const (sin (2 * t)))
  have h2 : HasDerivAt (fun s => radius u s * sin (2 * s - 2 * t)) (2 * radius u t) t := by
    have e1 : HasDerivAt (fun s : ℝ => 2 * s - 2 * t) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).sub_const (2 * t)
    exact ((hr.differentiable (by simp) t).hasDerivAt.mul e1.sin).congr_deriv (by simp; ring)
  have e : (fun s => radius u s * sin (2 * s - 2 * t)) = fun s =>
      trefoilLine u s 1 * cos (2 * t) - trefoilLine u s 0 * sin (2 * t) := by
    funext s
    rw [sin_sub]
    show _ = radius u s * sin (2 * s) * cos (2 * t) - radius u s * cos (2 * s) * sin (2 * t)
    ring
  rw [e] at h2
  have := h2.unique h1
  linarith [radius_pos hu t]

/-- The trefoil of the three-sphere, run with period `2π`, is isotopic to the right trefoil. -/
theorem isotopicB_rightTrefoil :
    (Knot.Link.ofPeriodOne Canon.KnotExample.trefoilKnot (Equiv.refl (Fin 1))).IsotopicB
      Knot.rightTrefoil := by
  refine Knot.Link.IsotopicB.symm (Knot.Link.isotopic_of_curveFamily _ _
    (fun u _ => trefoilLine u) (fun _ => contDiff_trefoilLine) (fun u _ _ t => ?_)
    (fun u hu _ => deriv_trefoilLine_ne_zero hu)
    (fun u hu i j s t h => ⟨Subsingleton.elim i j, trefoilLine_injective hu h⟩)
    (fun i t => ?_) fun i t => ?_)
  · have e2 : 2 * (t + 2 * π) = 2 * t + (2 : ℤ) * (2 * π) := by push_cast; ring
    have e3 : 3 * (t + 2 * π) = 3 * t + (3 : ℤ) * (2 * π) := by push_cast; ring
    simp only [trefoilLine, radius, height, e2, e3, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  · show _ = Knot.mirrorMap (Knot.trefoilCurve t)
    simp [trefoilLine, radius, height, Knot.mirrorMap_apply, Knot.trefoilCurve]
  · show _ = Canon.KnotExample.trefoilCurve ((2 * π)⁻¹ * t)
    have e : ∀ c : ℝ, 2 * π * (c * ((2 * π)⁻¹ * t)) = c * t := fun c => by field_simp
    simp only [trefoilLine, radius, height, Canon.KnotExample.trefoilCurve, e]
    ext j
    fin_cases j <;> simp <;> ring

/-- The trefoil of the three-sphere is isotopic to the right trefoil run with period one. -/
theorem trefoilKnot_isIsotopic :
    Canon.KnotExample.trefoilKnot.IsIsotopic Knot.rightTrefoil.toPeriodOne := by
  rw [← Knot.Link.toPeriodOne_ofPeriodOne Canon.KnotExample.trefoilKnot]
  exact Knot.Link.isIsotopic_toPeriodOne isotopicB_rightTrefoil

end Published3.Links
