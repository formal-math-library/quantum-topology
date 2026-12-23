import Canon.Lemmas.FloerAnalysis.LINK.GridColumns
import Canon.Lemmas.Links2.Proofs.LinkFloer.GridDiagram

/-!
# The link diagram of a grid diagram with the basepoints paired along the columns

The proofs also use the torus diagram of the transpose of a grid with another numbering of the black
dots, in which the white and the black dot of one column of the grid have the same number. It is the
official diagram of the link of the transposed grid with this numbering.

## Main results

* `Published2.Links.LinkFloerDiagram.gridColumns_eq`: the two diagrams agree.
-/

namespace Published2.Links.LinkFloerDiagram

/-- For every grid diagram `G` of grid number other than zero, the torus diagram with the basepoints
paired along the columns of `G` is the official Heegaard diagram of the link of the transposed grid.
The white dots keep their numbers, and the black dots are renumbered: the number `a` belongs to the
black dot in the column of `G` whose white dot lies in row `a`. -/
theorem gridColumns_eq {n : ℕ} [NeZero n] (G : Grid.Diagram n) :
    FloerAnalysis.Link.gridColumns G (NeZero.ne n) =
      { ofLinkDiagram (LinkFloer.gridDiagram G.transpose) (Equiv.refl (Fin n)) with
        z := (LinkFloer.gridDiagram G.transpose).z ∘ G.O.symm.trans G.X } :=
  rfl

end Published2.Links.LinkFloerDiagram
