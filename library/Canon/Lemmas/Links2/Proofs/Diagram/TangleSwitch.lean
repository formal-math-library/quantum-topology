/-
The tangle diagrams of the proofs with all crossings switched are the official mirror images.
-/
import Canon.Lemmas.Diagram.RationalShift
import Canon.Lemmas.Knot.SliceRibbon.PretzelSymmetry
import Canon.Published2.TangleDiagram.Mirror

/-!
# Tangle diagrams with all crossings switched

The proofs on rational tangles and those on pretzel knots switch all crossings of a tangle diagram
with four ends.  Both operations are the official mirror image of a tangle diagram, which is defined
for any number of ends.

## Main results

* `Published2.Links.Diagram.mirror_eq_switchCrossings`
* `Published2.Links.Diagram.mirror_eq_flipTangle`
-/

namespace Published2.Links.Diagram

/-- **Switching all crossings** of a tangle diagram with four ends, as in the proofs on rational
tangles, gives the official mirror image of the diagram. -/
theorem mirror_eq_switchCrossings (T : TangleB.PD 2 2) :
    TangleDiagram.mirror T = _root_.Diagram.switchCrossings T :=
  rfl

/-- Changing every crossing of a tangle diagram with four ends, as in the proofs on pretzel knots,
gives the official mirror image of the diagram. -/
theorem mirror_eq_flipTangle (T : TangleB.PD 2 2) :
    TangleDiagram.mirror T = _root_.Diagram.flipTangle T :=
  rfl

end Published2.Links.Diagram
