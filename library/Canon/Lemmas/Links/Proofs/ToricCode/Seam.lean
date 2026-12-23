import Canon.Lemmas.ToricCode.Torus
import Canon.Published.ToricCode.SquareLattice

/-!
# The straight cuts of the square lattice on the torus

The seams `TorusChain.seam` of the `L × L` square lattice on the torus are its straight cuts
`Published.ToricCode.straightCut`. The edge that leaves the vertex `(x, y)` in the direction `i` is
written `((x, y), i)` in the first and `(x, y, i)` in the second; the bijection between the two
namings is `Equiv.prodAssoc`.

## Main results

* `Published.Links.Seam.seam_eq_straightCut`: a seam is the straight cut of the same direction at
  the same coordinate.
-/

namespace Published.Links.Seam

variable {L : ℕ}

/-- **Seams are straight cuts.** The seam `TorusChain.seam b c`, the chain modulo 2 of the edges in
the direction `b` that start at the coordinate `c`, is `Published.ToricCode.straightCut b c`, for
both directions and all coordinates, once the edge `((x, y), i)` is written `(x, y, i)`. -/
theorem seam_eq_straightCut (b : Fin 2) (c : ZMod L) :
    TorusChain.seam b c =
      ToricCode.straightCut b c ∘ Equiv.prodAssoc (ZMod L) (ZMod L) (Fin 2) :=
  rfl

end Published.Links.Seam
