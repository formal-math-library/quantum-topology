/-
Framed tangles in the unit ball for the counter-proofs about admissible local moves: the empty
tangle, a framed circle and the first diameter with a framing in the planes perpendicular to it.
-/
import Canon.Knot.BallTangle.Framed
import Canon.Knot.BallTangle.Trivial
import Canon.Lemmas.Knot.BallTangleCurves

/-!
# Small framed tangles in the unit ball

* `Knot.FramedExample.void`: the empty framed tangle.
* `Knot.FramedExample.loop`: the circle of radius `1 / 2` about the first coordinate axis, framed
  by the direction of the axis.
* `Knot.FramedExample.framedAxis y z`: the first diameter of the unit ball, framed at the time
  `t` by the vector `(0, y t, z t)`.
-/

open Set Metric
open scoped ContDiff

namespace Knot.FramedExample

open Knot.BallCurve

/-- The empty framed tangle of the unit ball. -/
noncomputable def void :
    FramedBallTangle (0 : EuclideanSpace ℝ (Fin 3)) 1 ∅ ∅ where
  arcs := 0
  circles := 0
  arc := fun i => i.elim0
  circle := fun j => j.elim0
  arc_contDiff := fun i => i.elim0
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun i => i.elim0
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun i => i.elim0
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun i => i.elim0
  arc_mem_ball := fun i => i.elim0
  circle_mem_ball := fun j => j.elim0
  arc_zero_mem_sphere := fun i => i.elim0
  arc_one_mem_sphere := fun i => i.elim0
  arc_zero_transverse := fun i => i.elim0
  arc_one_transverse := fun i => i.elim0
  range_arc_zero := eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0
  range_arc_one := eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0
  arcFrame := fun i => i.elim0
  circleFrame := fun j => j.elim0
  arcFrame_contDiff := fun i => i.elim0
  circleFrame_contDiff := fun j => j.elim0
  circleFrame_periodic := fun j => j.elim0
  arcFrame_ne_smul := fun i => i.elim0
  circleFrame_ne_smul := fun j => j.elim0

/-- The empty tangle is trivial. -/
theorem isTrivial_void : void.toBallTangle.IsTrivial :=
  ⟨rfl, fun x => x, ⟨contDiff_id.contDiffOn, fun _ hx => hx, fun x => x, contDiff_id.contDiffOn,
    fun _ hx => hx, fun _ _ => rfl, fun _ _ => rfl⟩, fun p hp => by
    rcases hp with hp | hp
    · obtain ⟨i, -⟩ := mem_iUnion.1 hp
      exact i.elim0
    · obtain ⟨j, -⟩ := mem_iUnion.1 hp
      exact j.elim0⟩

/-- The circle of radius `1 / 2` about the first coordinate axis, framed by the direction of the
axis: a framed tangle without arcs. -/
noncomputable def loop :
    FramedBallTangle (0 : EuclideanSpace ℝ (Fin 3)) 1 ∅ ∅ where
  arcs := 0
  circles := 1
  arc := fun i => i.elim0
  circle := fun _ => ring (1 / 2)
  arc_contDiff := fun i => i.elim0
  circle_contDiff := fun _ => contDiff_ring _
  circle_periodic := fun _ => ring_periodic _
  arc_deriv_ne_zero := fun i => i.elim0
  circle_deriv_ne_zero := fun _ t => deriv_ring_ne_zero (by norm_num) t
  arc_injective := fun i => i.elim0
  circle_injective := fun j j' t ht t' ht' h =>
    ⟨Subsingleton.elim j j', ring_injOn (by norm_num) ht ht' h⟩
  arc_ne_circle := fun i => i.elim0
  arc_mem_ball := fun i => i.elim0
  circle_mem_ball := fun _ t => ring_mem_ball (by rw [abs_of_pos] <;> norm_num) t
  arc_zero_mem_sphere := fun i => i.elim0
  arc_one_mem_sphere := fun i => i.elim0
  arc_zero_transverse := fun i => i.elim0
  arc_one_transverse := fun i => i.elim0
  range_arc_zero := eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0
  range_arc_one := eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0
  arcFrame := fun i => i.elim0
  circleFrame := fun _ _ => vec 1 0 0
  arcFrame_contDiff := fun i => i.elim0
  circleFrame_contDiff := fun _ => contDiff_const
  circleFrame_periodic := fun _ _ => rfl
  arcFrame_ne_smul := fun i => i.elim0
  circleFrame_ne_smul := fun _ t a => by
    show vec 1 0 0 ≠ a • deriv (ring (1 / 2)) t
    rw [deriv_ring, smul_vec, Ne, vec_eq_iff]
    norm_num

/-- The first diameter of the unit ball, framed at the time `t` by the vector `(0, y t, z t)` of
the plane perpendicular to it. -/
noncomputable def framedAxis (y z : ℝ → ℝ) (hy : ContDiff ℝ ∞ y) (hz : ContDiff ℝ ∞ z)
    (hyz : ∀ t, y t ≠ 0 ∨ z t ≠ 0) :
    FramedBallTangle (0 : EuclideanSpace ℝ (Fin 3)) 1 {chord 0 1 (vec 1 0 0) 0}
      {chord 0 1 (vec 1 0 0) 1} where
  arcs := 1
  circles := 0
  arc := fun _ => chord 0 1 (vec 1 0 0)
  circle := fun j => j.elim0
  arc_contDiff := fun _ => contDiff_chord
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun _ t _ => by
    rw [deriv_chord, smul_vec, ← vec_zero, Ne, vec_eq_iff]
    norm_num
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun i i' t _ t' _ e =>
    ⟨Subsingleton.elim i i', chord_injective one_pos norm_vec_one_zero_zero e⟩
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_ball := fun _ _ ht => chord_mem_ball one_pos norm_vec_one_zero_zero ht
  circle_mem_ball := fun j => j.elim0
  arc_zero_mem_sphere := fun _ => chord_zero_mem_sphere one_pos norm_vec_one_zero_zero
  arc_one_mem_sphere := fun _ => chord_one_mem_sphere one_pos norm_vec_one_zero_zero
  arc_zero_transverse := fun _ => by
    rw [inner_deriv_chord_zero norm_vec_one_zero_zero]
    norm_num
  arc_one_transverse := fun _ => by
    rw [inner_deriv_chord_one norm_vec_one_zero_zero]
    norm_num
  range_arc_zero := show range (fun _ : Fin 1 => chord 0 1 (vec 1 0 0) 0) = _ from range_const
  range_arc_one := show range (fun _ : Fin 1 => chord 0 1 (vec 1 0 0) 1) = _ from range_const
  arcFrame := fun _ t => vec 0 (y t) (z t)
  circleFrame := fun j => j.elim0
  arcFrame_contDiff := fun _ => contDiff_vec contDiff_const hy hz
  circleFrame_contDiff := fun j => j.elim0
  circleFrame_periodic := fun j => j.elim0
  arcFrame_ne_smul := fun _ t _ a => by
    show vec 0 (y t) (z t) ≠ a • deriv (chord 0 1 (vec 1 0 0)) t
    rw [deriv_chord, smul_smul, smul_vec, Ne, vec_eq_iff]
    rintro ⟨-, h2, h3⟩
    rcases hyz t with h | h
    · exact h (by linarith)
    · exact h (by linarith)
  circleFrame_ne_smul := fun j => j.elim0

/-- The first diameter of the unit ball is a trivial tangle. -/
theorem isTrivial_framedAxis (y z : ℝ → ℝ) (hy : ContDiff ℝ ∞ y) (hz : ContDiff ℝ ∞ z)
    (hyz : ∀ t, y t ≠ 0 ∨ z t ≠ 0) : (framedAxis y z hy hz hyz).toBallTangle.IsTrivial :=
  ⟨rfl, fun x => x, ⟨contDiff_id.contDiffOn, fun _ hx => hx, fun x => x, contDiff_id.contDiffOn,
    fun _ hx => hx, fun _ _ => rfl, fun _ _ => rfl⟩, fun p hp => by
    rcases hp with hp | hp
    · obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hp
      show chord 0 1 (vec 1 0 0) t 2 = (0 : EuclideanSpace ℝ (Fin 3)) 2
      simp [chord]
    · obtain ⟨j, -⟩ := mem_iUnion.1 hp
      exact j.elim0⟩

/-- The start of the first diameter of the unit ball. -/
theorem chord_axis_zero : chord 0 1 (vec 1 0 0) 0 = vec (-1) 0 0 := by
  rw [chord_zero_one_vec, vec_eq_iff]
  norm_num

/-- The end of the first diameter of the unit ball. -/
theorem chord_axis_one : chord 0 1 (vec 1 0 0) 1 = vec 1 0 0 := by
  rw [chord_zero_one_vec, vec_eq_iff]
  norm_num

/-- The velocity of the first diameter of the unit ball. -/
theorem deriv_chord_axis (t : ℝ) : deriv (chord 0 1 (vec 1 0 0)) t = vec 2 0 0 := by
  rw [deriv_chord, smul_vec, vec_eq_iff]
  norm_num

end Knot.FramedExample
