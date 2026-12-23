/-
Equivalences among the edges of a quasicategory: the notion of the proofs and the official one.
-/
import Canon.AlgebraicTopology.Quasicategory.EdgeEquivalence
import Canon.Bridge.Proofs.Export.Higher.QuasicategoryEdges

/-!
# Equivalences among the edges of a quasicategory

`SSet.IsEquivalenceEdge_o` asks for an edge in the other direction together with triangles that
exhibit the two composites as identities.  The official `SSet.Edge.IsEquivalence` asks that the
class of the edge be an isomorphism of the homotopy category.  The official notion is defined for
the edges of quasicategories, and there the two agree.

## Main results

* `Published2.Links.Quasicategory.isEquivalenceEdge_iff`: the two notions agree for every edge of
  every quasicategory.
-/

universe u

open CategoryTheory Simplicial

namespace Published2.Links.Quasicategory

/-- An edge of a quasicategory has an inverse up to triangles if and only if it is an equivalence in
the official sense, that is, its class in the homotopy category is an isomorphism. -/
theorem isEquivalenceEdge_iff {X : SSet.{u}} [SSet.Quasicategory X] {x y : X _⦋0⦌}
    (e : SSet.Edge x y) : SSet.IsEquivalenceEdge_o e ↔ e.IsEquivalence :=
  (Export.Higher.sSetIsInvertibleEdge_iff e).symm.trans (SSet.isInvertibleEdge_iff_isIso_homMk e)

end Published2.Links.Quasicategory
