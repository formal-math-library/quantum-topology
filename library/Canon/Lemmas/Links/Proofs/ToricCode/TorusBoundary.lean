import Canon.CombinatorialMap.Witnesses.SquareTorus
import Canon.Lemmas.ToricCode.Torus
import Canon.Published.ToricCode.Chain

/-!
# Boundaries and face sums on the square lattice of the torus

The chains modulo 2 on the `L × L` square lattice of the torus have a boundary map from faces to
edges and a sum around every face. The proofs about this lattice write both as formulas in
coordinates, where an edge is a pair of a site and a direction. They are the boundary of faces and
the coboundary of edges of the lattice as a combinatorial map, whose edges are triples of the two
coordinates and the direction.

## Main results

* `Published.Links.TorusBoundary.faceBoundary_eq`: the boundary of a chain of faces.
* `Published.Links.TorusBoundary.plaquette_eq`: the sum of a chain of edges around every face.
-/

open CombinatorialMapB

namespace Published.Links.TorusBoundary

variable {L : ℕ} [NeZero L]

/-- **`TorusChain.faceBoundary` agrees with `Published.ToricCode.faceBoundary`.** On the square
lattice of the torus, of any size `L ≥ 1`, both give the same boundary of every chain of faces,
when the edge from the site `(x, y)` in the direction `b` is read as the triple `(x, y, b)`. -/
theorem faceBoundary_eq (c : ZMod L × ZMod L → ZMod 2) :
    TorusChain.faceBoundary c =
      ToricCode.faceBoundary (squareTorus L) c ∘ Equiv.prodAssoc (ZMod L) (ZMod L) (Fin 2) := by
  funext ⟨⟨x, y⟩, b⟩
  simp only [ToricCode.faceBoundary, Function.comp_apply, Fintype.linearCombination_apply,
    squareTorus_dual_star, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ToricCode.faceVec]
  fin_cases b <;>
    simp [TorusChain.faceBoundary, Pi.single_apply, Prod.ext_iff, mul_add, Finset.sum_add_distrib,
      Fintype.sum_prod_type, ite_and, ← sub_eq_iff_eq_add]

/-- **`TorusChain.plaquette` agrees with `CombinatorialMapB.boundary`.** On the square lattice of
the torus, of any size `L ≥ 1`, the sums of a chain of edges around the faces form the boundary of
the chain in the dual lattice, when the edge from the site `(x, y)` in the direction `b` is read as
the triple `(x, y, b)`. -/
theorem plaquette_eq (z : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    TorusChain.plaquette (z ∘ Equiv.prodAssoc (ZMod L) (ZMod L) (Fin 2)) =
      (squareTorus L).dual.boundary z := by
  funext p
  have h : (squareTorus L).dual.boundary z p = ToricCode.faceVec L p ⬝ᵥ z := by
    rw [boundary, Matrix.mulVecLin_apply]
    exact congrArg (· ⬝ᵥ z) (squareTorus_dual_star L p)
  rw [h, ToricCode.faceVec_dotProduct]
  simp only [TorusChain.plaquette, Function.comp_apply, Equiv.prodAssoc_apply, Prod.fst_add,
    Prod.snd_add, add_zero]
  ring

end Published.Links.TorusBoundary
