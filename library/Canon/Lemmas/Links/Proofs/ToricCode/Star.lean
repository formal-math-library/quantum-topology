import Canon.CombinatorialMap.Witnesses.SquareTorus

/-!
# The stars of the toric code

The support of a vertex operator of the toric code is described twice. `ToricCode.starVec` lists the
four edges at a vertex of the square lattice on the torus by their coordinates.
`CombinatorialMapB.star` is the star of a vertex of any combinatorial map: it counts the ends of
each edge at the vertex, modulo two. For the square lattice `CombinatorialMapB.squareTorus` they are
equal.

## Main results

* `Published.Links.ToricStar.starVec_eq_star`: the equality, for every vertex of every torus.
-/

namespace Published.Links.ToricStar

/-- `ToricCode.starVec` is `CombinatorialMapB.star` for the square lattice on the torus: for every
size `L ≥ 1` and every vertex `s` both take the same value at every edge. -/
theorem starVec_eq_star (L : ℕ) [NeZero L] (s : ZMod L × ZMod L) :
    ToricCode.starVec L s = (CombinatorialMapB.squareTorus L).star s :=
  (CombinatorialMapB.squareTorus_star L s).symm

end Published.Links.ToricStar
