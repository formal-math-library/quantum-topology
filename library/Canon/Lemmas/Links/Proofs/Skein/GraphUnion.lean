import Canon.Lemmas.Skein.GraphSum
import Canon.Published.Skein.GraphUnion
import Canon.Published.Skein.ThetaGraph

/-!
# Unions of graphs in a space, and the theta graph

The union of two graphs in a space `X` is defined twice, by `Skein.GraphRep.union` and by
`Published.Skein.graphUnion`, and so is the theta graph with `n` edges, by `Skein.SikoraGraph.theta`
and by `Published.Skein.thetaGraph`.  In both cases the two definitions are equal.

## Main results

* `Published.Links.GraphUnion.graphUnion`: the two unions of two graphs in `X` are equal.
* `Published.Links.GraphUnion.thetaGraph`: the two theta graphs with `n` edges are equal.
-/

universe u

namespace Published.Links.GraphUnion

open _root_.Skein

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- `Skein.GraphRep.union` and `Published.Skein.graphUnion` are the same operation: they give the
same graph with the same map to `X` for all graphs `f` and `g` in `X`. -/
theorem graphUnion (f g : GraphRep X n) : f.union g = Published.Skein.graphUnion f g :=
  rfl

/-- `Skein.SikoraGraph.theta` and `Published.Skein.thetaGraph` are the same graph for every number
`n` of edges: both run from `false` to `true` and give the edge `i` the number `i + 1` at its two
ends. -/
theorem thetaGraph (n : ℕ) : SikoraGraph.theta n = Published.Skein.thetaGraph n :=
  rfl

end Published.Links.GraphUnion
