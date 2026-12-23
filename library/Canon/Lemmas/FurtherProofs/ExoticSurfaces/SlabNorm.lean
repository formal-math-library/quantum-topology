/-
The distance from the centre of a point of the ball given by a place and a time.
-/
import Canon.Knot.BallSurface

/-!
# Times and distances in the four-ball

A point of the surface in the ball of a cobordism lies at half its time from the sphere.

## Main results

* `FurtherProofs.norm_slabToBall_eq`.
-/

open Knot

namespace FurtherProofs

/-- A point at the time `t` lies at the distance `t / 2` from the sphere. -/
theorem norm_slabToBall_eq {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p.2 < 2) :
    ‖slabToBall p‖ = 1 - p.2 / 2 := by
  rw [slabToBall, norm_smul, mem_sphere_zero_iff_norm.1 (stereoInv p.1).2, mul_one,
    Real.norm_eq_abs, abs_of_pos (by linarith)]

end FurtherProofs
