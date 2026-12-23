import Canon.CombinatorialMap.Witnesses.SquareTorus
import Canon.Published.ToricCode.Chain

/-!
# Cocycles of the square lattice on the torus

The condition `ToricCode.IsCocycle`, written in the coordinates of the `L × L` square lattice on the
torus, singles out the space `Published.ToricCode.cocycles` of the combinatorial map of this
lattice.

## Main results

* `Published.Links.ToricCodeCocycle.isCocycle_iff`: the two notions of a cocycle are the same.
-/

namespace Published.Links.ToricCodeCocycle

/-- **Cocycles of the toric code.** For each `L ≥ 1` and each labelling `z` of the edges of the
`L × L` square lattice on the torus by `0` and `1`, the condition `ToricCode.IsCocycle` holds for
`z` if and only if `z` lies in the space `Published.ToricCode.cocycles` of the combinatorial map of
the lattice. -/
theorem isCocycle_iff {L : ℕ} [NeZero L] (z : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    ToricCode.IsCocycle z ↔
      z ∈ Published.ToricCode.cocycles (CombinatorialMapB.squareTorus L) := by
  rw [ToricCode.isCocycle_iff_faceVec_dotProduct, Published.ToricCode.cocycles, LinearMap.mem_ker,
    CombinatorialMapB.boundary, funext_iff]
  exact forall_congr' fun p => by
    rw [← CombinatorialMapB.squareTorus_dual_star, Matrix.mulVecLin_apply]
    rfl

end Published.Links.ToricCodeCocycle
