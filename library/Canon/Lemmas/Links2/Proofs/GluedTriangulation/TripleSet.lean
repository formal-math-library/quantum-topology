/-
The triple lines of the dual spine of a gluing are its official singular set.
-/
import Canon.Topology.PiecewiseLinear.Spine.Witnesses.SpineSpecial

/-!
# The singular set of a dual spine

The proofs take the triple lines of the dual spine of a gluing of tetrahedra by coordinates, as the
points at which at least three of the four coordinates are largest. The official singular set of a
simple polyhedron is defined by the shape of small neighbourhoods. On dual spines the two agree.

## Main results

* `Published2.Links.DualSpine.tripleSet_eq`: the triple lines are the singular set.
-/

namespace Published2.Links.DualSpine

/-- **The triple lines `TetrahedralGluing.tripleSet` are the official singular set
`spineSingularSet`** of the dual spine, for every finite gluing of tetrahedra. -/
theorem tripleSet_eq {τ : Type} [Finite τ] (g : TetrahedralGluing τ) :
    g.tripleSet = spineSingularSet g.spineSet :=
  g.spineSingularSet_spineSet.symm

end Published2.Links.DualSpine
