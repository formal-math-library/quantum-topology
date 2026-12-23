/-
The circles of the all-`A` state counted in the proofs, and the official count of state circles.
-/
import Canon.Lemmas.ColoredJones.Tail.VertexGround

/-!
# The circles of the all-`A` state

The proofs on the tail of the coloured Jones polynomial count the circles of the all-`A` state that
pass through a crossing, `Diagram.PD.groundCircles`.  The official number of circles of a state,
`Diagram.PD.numCircles`, also counts the components without crossings.

## Main results

* `numCircles_eq_groundCircles_add_loops`: the two counts differ by the number of components
  without crossings.
* `groundCircles_eq_numCircles_iff`: they agree exactly for the diagrams all of whose components
  meet a crossing.
-/

namespace Published2.Links.GroundCircles

variable (D : Diagram.PD)

/-- The number of circles of the all-`A` state is the number of those through a crossing plus the
number of components without crossings. -/
theorem numCircles_eq_groundCircles_add_loops :
    D.numCircles (fun _ => false) = D.groundCircles + D.loops :=
  D.numCircles_eq _

/-- The circles through crossings are all the circles of the all-`A` state exactly when no
component is without crossings. -/
theorem groundCircles_eq_numCircles_iff :
    D.groundCircles = D.numCircles (fun _ => false) ↔ D.loops = 0 := by
  rw [numCircles_eq_groundCircles_add_loops]
  omega

end Published2.Links.GroundCircles
