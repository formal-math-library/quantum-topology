/-
The standard diagrams of small knots and links: official version and the HOMFLY-PT examples.
-/
import Canon.Diagram.Reidemeister
import Canon.Lemmas.Homfly.Examples
import Canon.Published2.StandardDiagram

/-!
# Standard diagrams among the examples of the HOMFLY-PT polynomial

The diagrams `LinkPoly.HomflyExample.*` on which the HOMFLY-PT polynomial is computed list the arcs
of each diagram, the official diagrams `Published2.StandardDiagram.*` are closures of braids.

## Main results

* `Published2.Links.StandardDiagram.loops_eq`: the diagrams of the trivial links are equal.
* `Published2.Links.StandardDiagram.homflyTrefoilLeft_isoCarrying`: the diagrams of the left-handed
  trefoil differ by a relabelling that carries the one orientation to the other.
-/

namespace Published2.Links.StandardDiagram

open Diagram LinkPoly

/-- The two diagrams of `k` circles without crossings are equal, for every `k`. -/
theorem loops_eq (k : ℕ) : HomflyExample.loops k = Published2.StandardDiagram.unlink k := by
  unfold HomflyExample.loops Published2.StandardDiagram.unlink
  congr 1 <;> exact funext fun d => d.1.elim0

/-- The two diagrams of the left-handed trefoil differ by a relabelling of the crossings and of
the four ends at each crossing, and it carries the orientation `trefoilLeftO` to the orientation
along the braid. -/
theorem homflyTrefoilLeft_isoCarrying :
    PD.IsoCarrying HomflyExample.trefoilLeft Published2.StandardDiagram.trefoilLeft
      HomflyExample.trefoilLeftO.out Published2.StandardDiagram.trefoilLeftOrientation.out := by
  decide

end Published2.Links.StandardDiagram
