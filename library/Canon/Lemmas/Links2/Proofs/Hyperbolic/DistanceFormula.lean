/-
The hyperbolic distance in the coordinates of the upper half-space.
-/
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Coordinates

/-!
# The distance formula of the upper half-space

The proofs about infinitesimal rigidity average over the hyperbolic balls in the coordinates of the
upper half-space. They use the function `SpineCalculus.InfinitesimalRigidity.pairQuad` of two
points, which is determined by the official distance `Hyperbolic.UpperHalfSpace.hyperbolicDist`.

## Main results

* `Published2.Links.DistanceFormula.pairQuad_eq`
-/

open Hyperbolic SpineCalculus.InfinitesimalRigidity

namespace Published2.Links.DistanceFormula

/-- **The function of two points in the proofs is a function of the distance.** For any two points
of hyperbolic space at distance `d`, in the sense of the official `UpperHalfSpace.hyperbolicDist`,
the function `pairQuad` has the value `2 (cosh d - 1)` at their coordinates. -/
theorem pairQuad_eq (p q : UpperHalfSpace) :
    pairQuad p.coords q.coords = 2 * (Real.cosh (UpperHalfSpace.hyperbolicDist p q) - 1) := by
  have hp := p.t_pos
  have hq := q.t_pos
  have h := UpperHalfSpace.cosh_dist p q
  rw [show dist p q = UpperHalfSpace.hyperbolicDist p q from rfl] at h
  rw [h, pairQuad, ← neg_sub, Complex.normSq_neg]
  change (Complex.normSq (p.z - q.z) + (q.t - p.t) ^ 2) / (q.t * p.t) = _
  field_simp
  ring

end Published2.Links.DistanceFormula
