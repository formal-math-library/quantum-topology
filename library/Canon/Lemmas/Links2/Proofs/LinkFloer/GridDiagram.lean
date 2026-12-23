import Canon.Lemmas.FloerAnalysis.LINK.GridDiagramBridge
import Canon.Lemmas.Links2.Proofs.LinkFloer.Diagram
import Canon.Published2.LinkFloer.Grid

/-!
# The link diagram of a grid diagram

The proofs build the torus diagram of a grid diagram as a numbered diagram, in which the columns
number the basepoints. It is the official diagram of the link of the grid with this numbering.

## Main results

* `Published2.Links.LinkFloerDiagram.gridPointed_eq`: the two diagrams agree.
-/

namespace Published2.Links.LinkFloerDiagram

/-- For every grid number other than zero, the numbered torus diagram of a grid diagram is the
official Heegaard diagram of its link, with the basepoints numbered by their columns. -/
theorem gridPointed_eq {n : ℕ} [NeZero n] (G : Grid.Diagram n) :
    FloerAnalysis.Link.gridPointed G (NeZero.ne n) =
      ofLinkDiagram (LinkFloer.gridDiagram G) (Equiv.refl (Fin n)) :=
  rfl

end Published2.Links.LinkFloerDiagram
