/-
A framed circle of any radius less than `1` in the unit ball, for the counter-proofs about
admissible local moves.
-/
import Canon.Lemmas.Knot.FramedTangleExamples

/-!
# Framed circles in the unit ball

* `Knot.FramedExample.ringTangle ρ`: the circle of radius `ρ` about the first coordinate axis,
  framed by the direction of the axis.
-/

open Set Metric
open scoped ContDiff

namespace Knot.FramedExample

open Knot.BallCurve

/-- The circle of radius `ρ` about the first coordinate axis, framed by the direction of the
axis: a framed tangle without arcs in the unit ball. -/
noncomputable def ringTangle (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    FramedBallTangle (0 : EuclideanSpace ℝ (Fin 3)) 1 ∅ ∅ where
  arcs := 0
  circles := 1
  arc := fun i => i.elim0
  circle := fun _ => ring ρ
  arc_contDiff := fun i => i.elim0
  circle_contDiff := fun _ => contDiff_ring _
  circle_periodic := fun _ => ring_periodic _
  arc_deriv_ne_zero := fun i => i.elim0
  circle_deriv_ne_zero := fun _ t => deriv_ring_ne_zero h0.ne' t
  arc_injective := fun i => i.elim0
  circle_injective := fun j j' t ht t' ht' h =>
    ⟨Subsingleton.elim j j', ring_injOn h0.ne' ht ht' h⟩
  arc_ne_circle := fun i => i.elim0
  arc_mem_ball := fun i => i.elim0
  circle_mem_ball := fun _ t => ring_mem_ball (by rw [abs_of_pos h0]; exact h1) t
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
    show vec 1 0 0 ≠ a • deriv (ring ρ) t
    rw [deriv_ring, smul_vec, Ne, vec_eq_iff]
    norm_num

/-- The multiplication by `k` takes the circle of radius `ρ` to the circle of radius `k * ρ`. -/
theorem smul_ring (k ρ t : ℝ) : k • ring ρ t = ring (k * ρ) t := by
  rw [ring, ring, smul_vec, vec_eq_iff]
  exact ⟨mul_zero _, by ring, by ring⟩

/-- The multiplication by `k` takes the velocity of the circle of radius `ρ` to the velocity of
the circle of radius `k * ρ`. -/
theorem smul_deriv_ring (k ρ t : ℝ) : k • deriv (ring ρ) t = deriv (ring (k * ρ)) t := by
  rw [deriv_ring, deriv_ring, smul_vec, vec_eq_iff]
  exact ⟨mul_zero _, by ring, by ring⟩

end Knot.FramedExample
