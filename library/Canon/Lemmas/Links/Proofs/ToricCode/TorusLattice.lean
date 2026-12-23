import Canon.CombinatorialMap.SquareTorus
import Canon.Lemmas.ToricCode.Torus
import Mathlib.Data.Sym.Sym2

/-!
# The edges of the square lattice on the torus

The library has two presentations of the edges of the `L × L` square lattice on the torus. In the
combinatorial map `CombinatorialMapB.squareTorus L` they are the triples `(x, y, i)`, in
`TorusChain.Edge L` the pairs `((x, y), i)`. Regrouping the coordinates keeps the two ends of an
edge and the two faces beside it.

## Main definitions

* `Published.Links.TorusLattice.edgeEquiv`: the bijection of the two kinds of edges.

## Main results

* `Published.Links.TorusLattice.ends_and_faces_edgeEquiv`: the edges have the same ends and lie
  between the same faces.
-/

open CombinatorialMapB hiding dual
open TorusChain

namespace Published.Links.TorusLattice

variable (L : ℕ)

/-- The edge `((x, y), i)` of `TorusChain.Edge L` as the edge `(x, y, i)` of
`CombinatorialMapB.squareTorus L`. -/
def edgeEquiv : Edge L ≃ ZMod L × ZMod L × Fin 2 :=
  Equiv.prodAssoc (ZMod L) (ZMod L) (Fin 2)

variable {L}

/-- **The edges of the two square lattices on the torus agree.** Let `d` be one of the two ends, in
`CombinatorialMapB.squareTorus L`, of the edge that corresponds to `e` in `TorusChain.Edge L`. Then
the ends of the edge lie at `TorusChain.src e` and `TorusChain.tgt e`, and the faces on its two
sides are those between which `e` lies: the boundary `TorusChain.faceBoundary x` of a chain `x` of
faces has at `e` the sum of the values of `x` at these two faces. -/
theorem ends_and_faces_edgeEquiv [NeZero L] (e : Edge L) {d : ZMod L × ZMod L × Fin 4}
    (hd : (squareTorus L).edge d = edgeEquiv L e) :
    s((squareTorus L).vert d, (squareTorus L).vert ((squareTorus L).flip d)) = s(src e, tgt e) ∧
      ∀ x, faceBoundary x e =
        x ((squareTorus L).face d) + x ((squareTorus L).face ((squareTorus L).flip d)) := by
  obtain rfl : (edgeEquiv L).symm ((squareTorus L).edge d) = e := by rw [hd, Equiv.symm_apply_apply]
  obtain ⟨x, y, k⟩ := d
  fin_cases k <;>
    simp [squareTorus, ofTables, squareTorusEdge, squareTorusFlip, squareTorusFlipFun,
      squareTorusFace, edgeEquiv, faceBoundary, src, tgt, Function.Involutive.toPerm, add_comm]

end Published.Links.TorusLattice
