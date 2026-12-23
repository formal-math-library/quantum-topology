import Canon.Lemmas.Links2.Proofs.Clasper.YFiltration
import Canon.Published2.Clasper.SchemeBrackets

/-!
# The alternating sums of graph schemes

`Canon.graphSchemeBrackets M k` is the set of the alternating sums over the subfamilies of the graph
schemes of degree `k` in the manifolds that are `Y_1`-equivalent to `M`. It is the official set of
these sums.

## Main results

* `Published2.Links.YFiltration.image_schemeBrackets`: the two sets agree.
-/

namespace Published2.Links.YFiltration

/-- **The alternating sums of graph schemes agree**: for every closed oriented 3-manifold and every
degree the isomorphism of the groups of manifolds carries the official sums onto those of the
proofs. -/
theorem image_schemeBrackets (M : BordismB.ClosedOrientedManifold 3) (k : ℕ) :
    groupEquiv M '' Clasper.schemeBrackets M k = Canon.graphSchemeBrackets M.toOther k :=
  image_isSchemeBracket M k

end Published2.Links.YFiltration
