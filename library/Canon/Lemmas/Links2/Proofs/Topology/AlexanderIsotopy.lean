import Canon.Lemmas.Links2.Proofs.Topology.AlexanderTrick
import Canon.Lemmas.Port.Topology.Plane.DiscArcs

/-!
# The Alexander isotopy in the plane, second copy

The proofs hold two copies of the Alexander isotopy of a map of the plane, `Canon.alexander` and
`Port.alexander`. They are the same maps, so both are the official Alexander isotopy.

## Main results

* `Published2.Links.AlexanderTrick.portAlexander_eq`: the two copies are the same.
* `Published2.Links.AlexanderTrick.portAlexander_eq_isotopy`: the second copy is the official
  isotopy on the closed disc.
-/

open Metric

namespace Published2.Links.AlexanderTrick

/-- The two copies of the Alexander isotopy of a map of the plane are the same, for all maps, times
and points. -/
theorem portAlexander_eq (h : ℂ → ℂ) (t : ℝ) (x : ℂ) :
    Port.alexander h t x = Canon.alexander h t x :=
  rfl

/-- For every homeomorphism of the plane that rests outside the open unit disc and at all times, the
second copy too restricts on the closed disc to the official Alexander isotopy of the restricted
homeomorphism. -/
theorem portAlexander_eq_isotopy (h : {h : ℂ ≃ₜ ℂ // ∀ x, 1 ≤ ‖x‖ → h x = x}) (t : unitInterval)
    (x : closedBall (0 : ℂ) 1) :
    Port.alexander h.1 t x = (Published2.AlexanderTrick.isotopy (restrictDisc h) t).1 x :=
  alexander_eq_isotopy h t x

end Published2.Links.AlexanderTrick
