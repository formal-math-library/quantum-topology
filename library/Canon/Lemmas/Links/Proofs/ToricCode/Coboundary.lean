import Canon.CombinatorialMap.Witnesses.SquareTorus
import Canon.Published.ToricCode.Chain
import Canon.Published.ToricCode.SquareLattice

/-!
# Coboundaries and face boundaries on the square lattice on the torus

The proofs about the toric code use formulas for the coboundary of a chain of vertices, for the
boundary of a face and for a cut that winds around the torus, in the coordinates of the `L × L`
square lattice on the torus. They are the coboundary map and the boundaries of the faces of the
combinatorial map `CombinatorialMapB.squareTorus L`, and the straight cuts of the lattice.

## Main results

* `Published.Links.ToricCoboundary.coboundary_eq`: the coboundary.
* `Published.Links.ToricCoboundary.faceVec_eq`: the boundary of a face.
* `Published.Links.ToricCoboundary.loopH_eq`: the cut of horizontal edges.
-/

namespace Published.Links.ToricCoboundary

/-- The coboundary `ToricCode.coboundary` of a chain of vertices is its image under the coboundary
map `Published.ToricCode.coboundary` of the square lattice on the torus. -/
theorem coboundary_eq (L : ℕ) [NeZero L] (f : ZMod L × ZMod L → ZMod 2) :
    _root_.ToricCode.coboundary f =
      Published.ToricCode.coboundary (CombinatorialMapB.squareTorus L) f := by
  funext e
  rw [Published.ToricCode.coboundary, Fintype.linearCombination_apply, Finset.sum_apply]
  simp only [CombinatorialMapB.squareTorus_star, Pi.smul_apply, smul_eq_mul]
  obtain ⟨x, y, d⟩ := e
  fin_cases d
  · simp [_root_.ToricCode.coboundary_apply_zero, _root_.ToricCode.starVec_apply_zero, mul_add,
      Finset.sum_add_distrib]
  · simp [_root_.ToricCode.coboundary_apply_one, _root_.ToricCode.starVec_apply_one, mul_add,
      Finset.sum_add_distrib]

/-- The chain `ToricCode.faceVec` of the four sides of a face is the boundary of the face, which is
its star `CombinatorialMapB.star` in the dual map of the square lattice on the torus. -/
theorem faceVec_eq (L : ℕ) [NeZero L] (p : ZMod L × ZMod L) :
    _root_.ToricCode.faceVec L p = (CombinatorialMapB.squareTorus L).dual.star p :=
  (CombinatorialMapB.squareTorus_dual_star L p).symm

/-- The chain `ToricCode.loopH` of the horizontal edges that leave a column is the straight cut
`Published.ToricCode.straightCut` of the first kind. -/
theorem loopH_eq {L : ℕ} (c : ZMod L) :
    _root_.ToricCode.loopH c = Published.ToricCode.straightCut 0 c :=
  funext fun _ => if_congr and_comm rfl rfl

end Published.Links.ToricCoboundary
