/-
The reduced labellings in the proofs and the official ones.
-/
import Canon.Lemmas.FloerAnalysis.BDC.ExteriorModel
import Canon.Published2.ReducedLabelling

/-!
# Reduced labellings

`FloerAnalysis.Exterior.ReducedLabel` is the type of the labellings of the circles of a state that
give the marked circle the unit.  It is the official set `Published2.reducedLabellings`, taken as a
type, for every diagram, every state and every marked arc.

## Main statement

* `Published2.Links.ReducedCube.reducedLabel_eq`: the two are equal.
-/

namespace Published2.Links.ReducedCube

/-- The type of the reduced labellings in the proofs is the official set of reduced labellings. -/
theorem reducedLabel_eq (D : Diagram.PD) (p : D.Edge) (s : D.State) :
    FloerAnalysis.Exterior.ReducedLabel D p s = ↥(Published2.reducedLabellings D s p) := rfl

end Published2.Links.ReducedCube
