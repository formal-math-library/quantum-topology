import Canon.Diagram.Reidemeister
import Canon.Lemmas.Diagram.HopfProjection
import Canon.Published.LinkDiagram.HopfLink

/-!
# The standard diagram of the Hopf link: two codes

The codes `Diagram.Example.hopfCode` and `Published.LinkDiagram.hopf` record the same diagram of the
Hopf link. They differ in the labels of the four ends of strands at the crossings: at each crossing
the labels are turned, by two places at the crossing `0` and by one place at the crossing `1`. The
same relabelling carries the orientation `Diagram.Example.hopfCodeOrientation` to
`Published.LinkDiagram.hopfOrientation`.

## Main results

* `Published.Links.HopfCode.iso_hopf`: the two codes describe the same diagram.
* `Published.Links.HopfCode.isoCarrying_hopf`: they do so with their orientations.
-/

namespace Published.Links.HopfCode

open Diagram Diagram.Example

/-- **The two oriented diagrams of the Hopf link agree**: a relabelling of the ends of strands at
the crossings takes the code `Diagram.Example.hopfCode` to the code `Published.LinkDiagram.hopf`,
and the directions of the orientation `Diagram.Example.hopfCodeOrientation` to those of the
orientation `Published.LinkDiagram.hopfOrientation`. Neither diagram has a component without
crossings. -/
theorem isoCarrying_hopf :
    hopfCode.IsoCarrying LinkDiagram.hopf hopfCodeOrientation.out LinkDiagram.hopfOrientation.out :=
  ⟨rfl, Equiv.refl _, fun c => if c.val = 0 then 2 else 1, by decide, by decide, by decide⟩

/-- **The two diagrams of the Hopf link agree**: the codes `Diagram.Example.hopfCode` and
`Published.LinkDiagram.hopf` are the same up to a relabelling. -/
theorem iso_hopf : hopfCode.Iso LinkDiagram.hopf :=
  ⟨rfl, Equiv.refl _, fun c => if c.val = 0 then 2 else 1, by decide, by decide⟩

end Published.Links.HopfCode
