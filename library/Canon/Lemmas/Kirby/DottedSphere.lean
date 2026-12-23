/-
The hollow ball without discs.
-/
import Canon.Kirby.Dotted
import Canon.Lemmas.Kirby.DottedBasic
import Canon.Lemmas.Kirby.TraceBoundary

/-!
# The hollow ball without discs

Without dotted components the 4-sphere is the double of the 4-ball: the hollow ball without
discs is the closed unit ball, and its boundary is the unit sphere.

* `Kirby.DottedSphere.hollowBall_empty`: the hollow ball without discs is the closed unit ball.
* `Kirby.DottedSphere.hollowSphere_empty`: its boundary is the unit sphere.
-/

open Metric

namespace Kirby.DottedSphere

/-- The hollow ball without discs is the closed unit ball. -/
theorem hollowBall_empty (ε : ℝ) :
    hollowBall ∅ ε = closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  ext p
  simp [hollowBall]

/-- The boundary of the hollow ball without discs is the unit sphere. -/
theorem hollowSphere_empty (ε : ℝ) :
    hollowSphere ∅ ε = sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  ext p
  simp only [hollowSphere, hollowBall_empty, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    false_and, exists_false, or_false, mem_closedBall_zero_iff, mem_sphere_zero_iff_norm]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

end Kirby.DottedSphere
