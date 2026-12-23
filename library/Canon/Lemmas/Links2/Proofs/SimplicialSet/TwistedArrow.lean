import Canon.Lemmas.InfinityCat.TwistedArrow.InitialVertex

/-!
# Identities as twisted arrows

The vertices of the official simplicial set `SSet.edgewiseSubdivision` of twisted arrows are the
edges.  The twisted arrow `SSet.TwistedArrow.idArrow c` of the proofs is the identity of the vertex
`c`.

## Main results

* `Published2.Links.TwistedArrow.idArrow_eq`
-/

universe u

open CategoryTheory Simplicial SSet

namespace Published2.Links.TwistedArrow

/-- As an edge, the twisted arrow `idArrow c` is the identity of the vertex `c`. -/
theorem idArrow_eq {X : SSet.{u}} (c : X _⦋0⦌) :
    SSet.TwistedArrow.idArrow c = (Edge.id c).edge :=
  congrArg (fun g => X.map g c)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

end Published2.Links.TwistedArrow
