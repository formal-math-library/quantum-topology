import Canon.Bridge.Proofs.Export.Invariant.ClosureCode
import Canon.Lemmas.Links2.Proofs.Diagram.OrientedCode

/-!
# Diagrams of closed braids in two versions

The diagram of a closed braid word is a labelled code `Braid.closureDiagram w`, directed down the
braid by `Braid.closureOrientation w`, or an oriented code `Canon.BraidWord.closureDiagram w`, in
which the lower strand of every crossing runs into the slot `0`. For every braid word both are the
same diagram.

## Main results

* `Published2.Links.Braid.toLinkDiagram_closureDiagram`: the codes agree.
* `Published2.Links.Braid.isCodeOf_closureDiagram_iff`: they are read off the same plane diagrams.
-/

namespace Published2.Links.Braid

variable {n m : ℕ} (w : List (Fin (n - 1) × Bool))

/-- **The diagrams of closed braids agree.** For every braid word `w`, the code
`Braid.closureDiagram w` with the direction down the braid, written with the slot `0` of every
crossing at the incoming end of the lower strand, is the code `Canon.BraidWord.closureDiagram w`,
with the same numbering of the crossings. -/
theorem toLinkDiagram_closureDiagram :
    (_root_.Braid.closureDiagram w).toLinkDiagram (_root_.Braid.closureOrientation w) =
      Canon.BraidWord.closureDiagram w :=
  Export.toLinkDiagram_closureDiagram w

/-- The plane diagrams with the code `Canon.BraidWord.closureDiagram w` are those that are presented
by `Braid.closureDiagram w`, directed down the braid. -/
theorem isCodeOf_closureDiagram_iff (E : _root_.Diagram.PlaneDiagram m) :
    Diagram.IsCodeOf (Canon.BraidWord.closureDiagram w) E ↔
      (_root_.Braid.closureDiagram w).Presents (_root_.Braid.closureOrientation w) E := by
  rw [← toLinkDiagram_closureDiagram, Diagram.isCodeOf_toLinkDiagram_iff]

end Published2.Links.Braid
