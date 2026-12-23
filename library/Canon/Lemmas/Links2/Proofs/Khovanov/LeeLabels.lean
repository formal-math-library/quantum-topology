import Canon.Lemmas.Lee.Oriented
import Canon.Published2.KhovanovHomology.CoherentLabels

/-!
# The labels of Lee's canonical generators

The proofs say with `KhovanovB.EnhancedState.AgreesAt` that a labelled resolution has, at one corner
of a crossing, the labels of Lee's canonical generator of an orientation.  This is the official
notion of coherent labels.

## Main statements

* `Published2.Links.Lee.isCoherentAt_iff_agreesAt`: the two notions agree.
-/

open Diagram KhovanovB

namespace Published2.Links.Lee

/-- **Coherent labels**: a labelled resolution is coherent at a corner exactly if it agrees with the
orientation there in the sense of the proofs. -/
theorem isCoherentAt_iff_agreesAt {D : PD} (o : D.Orientation) (x : EnhancedState D) (d : D.Dart) :
    KhovanovHomology.IsCoherentAt D o x d ↔ x.AgreesAt o d := by
  change (_ ↔ x.colour (D.edgeOf d) ≠ x.colour (D.edgeOf (D.rot d))) ↔
    (x.colour (D.edgeOf (D.rot d)) = x.colour (D.edgeOf d) ↔ o.out (D.rot d) ≠ o.out d)
  rw [ne_comm, eq_comm]
  tauto

end Published2.Links.Lee
