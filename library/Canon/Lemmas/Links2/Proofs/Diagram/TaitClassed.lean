import Canon.Lemmas.JonesCounting.TaitClassed
import Canon.Lemmas.Links2.Proofs.Diagram.CheckerboardTables

/-!
# The Tait graph of a word as a multigraph with two classes of edges

The reductions for the Jones polynomial use the checkerboard graph of a link diagram as a list of
edges on numbers, with a class for each edge. This is the Tait graph of the black regions: the edges
of class `1` are the positive ones, and those of class `0` the negative ones.

## Main results

* `Published2.Links.Diagram.taitClassed_eq_ofFn`: the two graphs agree.
-/

namespace Published2.Links.Diagram

open _root_.Diagram JonesCounting Published3.LinkDiagram

/-- **The multigraph with two classes of edges** is the Tait graph of the black regions, for all
link diagrams: its vertices are the numbers of the darts, the edge of a crossing joins the regions
at its darts `0` and `2`, which are given by their numbers, the edges of class `1` are the positive
ones, and the numbers of no region are vertices without edges. -/
theorem taitClassed_eq_ofFn (D : PD) : taitClassed D = ⟨4 * D.numCrossings, List.ofFn fun c =>
    ((circleLabel D (c, 0), circleLabel D (c, 2)),
      if IsPositiveEdge D (checker D) c then 1 else 0)⟩ := by
  simp [taitClassed, checkerState_eq_decide]

end Published2.Links.Diagram
