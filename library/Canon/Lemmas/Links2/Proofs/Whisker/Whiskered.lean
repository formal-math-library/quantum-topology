/-
The whiskered space of the proofs and the official one.
-/
import Canon.Lemmas.Topology.Whisker
import Canon.Published2.Whisker

/-!
# The whiskered space of the proofs and the official one

## Main results

* `Published2.Links.Whiskered.whiskered_eq`: the two pointed spaces are the same.
-/

universe u

namespace Published2.Links.Whiskered

/-- **The whiskered spaces agree**: the official whiskered space of a pointed space is that of the
proofs, an interval attached at its end `0` to the base point, pointed at the other end. -/
theorem whiskered_eq (X : PointedTopCat.{u}) :
    Whisker.whiskered X = .of (Topology.Whisker X.pt) (Topology.Whisker.arc X.pt 1) := rfl

end Published2.Links.Whiskered
