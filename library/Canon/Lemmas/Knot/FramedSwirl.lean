/-
The twisted diameter of the unit ball with the framing that the twist carries along, for the
tests about isotopy of framed tangles and local moves.
-/
import Canon.Lemmas.Knot.FramedTangleExamples

/-!
# The framed swirl

* `Knot.FramedExample.swirlFrame`: the second coordinate vector along the first diameter of the
  unit ball, carried along by the derivative of the twist.
* `Knot.FramedExample.framedSwirl`: the swirl, the image of the first diameter under the twist,
  with this framing.
-/

open Set Metric
open scoped ContDiff

namespace Knot.FramedExample

open Knot.BallCurve

/-- Where the twist moves nothing its derivative is the identity. -/
theorem fderiv_twist_of_lt {x : EuclideanSpace ℝ (Fin 3)} (hx : 1 / 2 < ‖x‖ ^ 2) :
    fderiv ℝ twist x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
  have ho : IsOpen {y : EuclideanSpace ℝ (Fin 3) | 1 / 2 < ‖y‖ ^ 2} :=
    isOpen_lt continuous_const (continuous_norm.pow 2)
  have h : twist =ᶠ[nhds x] id := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact spin_of_eq_zero (twistProfile_of_ge (le_of_lt hy)) 1
  rw [h.fderiv_eq, fderiv_id]

/-- The second coordinate vector at the point of the first diameter of the unit ball at the time
`t`, carried along by the derivative of the twist. -/
noncomputable def swirlFrame (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ twist (chord 0 1 (vec 1 0 0) t) (vec 0 1 0)

/-- The framing of the swirl is smooth. -/
theorem contDiff_swirlFrame : ContDiff ℝ ∞ swirlFrame :=
  ((contDiff_twist.fderiv_right (m := ∞) (by simp)).comp contDiff_chord).clm_apply
    contDiff_const

/-- Near the ends of the diameter the twist does not move the second coordinate vector. -/
theorem swirlFrame_of_le {t : ℝ} (ht : 1 / 2 < (2 * t - 1) ^ 2) : swirlFrame t = vec 0 1 0 := by
  rw [swirlFrame, fderiv_twist_of_lt]
  · rfl
  · rw [chord_zero_one_vec, norm_sq_vec]
    nlinarith

/-- The framing of the swirl is nowhere tangent to it. -/
theorem swirlFrame_ne_smul (t a : ℝ) : swirlFrame t ≠ a • deriv swirl t := by
  rw [deriv_swirl, ← map_smul]
  intro h
  have h0 := fderiv_spin_injective contDiff_twistProfile (chord 0 1 (vec 1 0 0) t) 1 h
  rw [deriv_chord_axis, smul_vec, vec_eq_iff] at h0
  norm_num at h0

/-- The swirl, the first diameter of the unit ball with its middle part turned by a quarter turn,
framed by the second coordinate vector carried along by the twist. -/
noncomputable def framedSwirl :
    FramedBallTangle (0 : EuclideanSpace ℝ (Fin 3)) 1 {chord 0 1 (vec 1 0 0) 0}
      {chord 0 1 (vec 1 0 0) 1} where
  arcs := 1
  circles := 0
  arc := fun _ => swirl
  circle := fun j => j.elim0
  arc_contDiff := fun _ => contDiff_swirl
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun _ t _ => deriv_swirl_ne_zero t
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun i i' t _ t' _ h => ⟨Subsingleton.elim i i', swirl_injective h⟩
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_ball := fun _ t ht => by
    rw [mem_ball, dist_swirl]
    exact chord_mem_ball one_pos norm_vec_one_zero_zero ht
  circle_mem_ball := fun j => j.elim0
  arc_zero_mem_sphere := fun _ => by
    rw [mem_sphere, dist_swirl]
    exact chord_zero_mem_sphere one_pos norm_vec_one_zero_zero
  arc_one_mem_sphere := fun _ => by
    rw [mem_sphere, dist_swirl]
    exact chord_one_mem_sphere one_pos norm_vec_one_zero_zero
  arc_zero_transverse := fun _ => by
    rw [deriv_swirl_zero, swirl_eq_chord (by norm_num),
      inner_deriv_chord_zero norm_vec_one_zero_zero]
    norm_num
  arc_one_transverse := fun _ => by
    rw [deriv_swirl_one, swirl_eq_chord (by norm_num),
      inner_deriv_chord_one norm_vec_one_zero_zero]
    norm_num
  range_arc_zero := by
    show range (fun _ : Fin 1 => swirl 0) = _
    rw [range_const, swirl_eq_chord (by norm_num)]
  range_arc_one := by
    show range (fun _ : Fin 1 => swirl 1) = _
    rw [range_const, swirl_eq_chord (by norm_num)]
  arcFrame := fun _ => swirlFrame
  circleFrame := fun j => j.elim0
  arcFrame_contDiff := fun _ => contDiff_swirlFrame
  circleFrame_contDiff := fun j => j.elim0
  circleFrame_periodic := fun j => j.elim0
  arcFrame_ne_smul := fun _ t _ a => swirlFrame_ne_smul t a
  circleFrame_ne_smul := fun j => j.elim0

end Knot.FramedExample
