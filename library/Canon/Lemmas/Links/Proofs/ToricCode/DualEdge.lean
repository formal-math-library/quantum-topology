import Canon.Published.ToricCode.SquareLattice
import Canon.ToricCode.RandomBond.Proofs.OptimalDecoding

/-!
# Dual edges and dual chains of the square lattice on the torus

The dual lattice of the `L × L` square lattice on the torus is again an `L × L` square lattice. In
`Published.ToricCode.dualEdge` its vertex inside the face `(x, y)` is named `(x, y)`; in
`TorusChain.dual` it is named `(-x, -y)`. The names differ by the point reflection of the lattice at
the vertex `(0, 0)`, and so do the dual edges and the dual chains.

## Main definitions

* `Published.Links.ToricCode.pointReflection`: the point reflection of the lattice, on the edges.

## Main results

* `Published.Links.ToricCode.dual_eq`: the dual edges agree up to the point reflection.
* `Published.Links.ToricCode.dualEquiv_eq`: the dual chains agree up to the point reflection.
* `Published.Links.ToricCode.dual_eq_dualEdge_iff`: without the point reflection they agree for
  `L = 1` only.
-/

namespace Published.Links.ToricCode

open TorusChain

/-- The point reflection `v ↦ -v` of the `L × L` square lattice on the torus, on the edges: the edge
from `v` to `w` goes to the edge from `-w` to `-v`. -/
def pointReflection (L : ℕ) : Equiv.Perm (Edge L) :=
  Function.Involutive.toPerm (fun e => (-tgt e, e.2)) fun e => by
    refine Prod.ext ?_ rfl
    change -(-tgt e + ![(1, 0), (0, 1)] e.2) = e.1
    simp

variable {L : ℕ}

/-- The first endpoint of a reflected edge is the reflected second endpoint. -/
theorem src_pointReflection (e : Edge L) : src (pointReflection L e) = -tgt e :=
  rfl

/-- The second endpoint of a reflected edge is the reflected first endpoint. -/
theorem tgt_pointReflection (e : Edge L) : tgt (pointReflection L e) = -src e := by
  change -(e.1 + ![(1, 0), (0, 1)] e.2) + ![(1, 0), (0, 1)] e.2 = -e.1
  simp

/-- The point reflection respects the boundaries of chains. -/
theorem boundary_comp_pointReflection [NeZero L] (z : Edge L → ZMod 2) (v : Site L) :
    EdgeTrail.boundary src tgt (z ∘ pointReflection L) v = EdgeTrail.boundary src tgt z (-v) := by
  refine Fintype.sum_equiv (pointReflection L) _ _ fun e => ?_
  simp only [src_pointReflection, tgt_pointReflection, neg_inj, Function.comp_apply]
  rw [add_comm (ite _ _ _)]

/-- **The dual edges agree**: the dual edge `TorusChain.dual` of an edge is the point reflection of
its dual edge `Published.ToricCode.dualEdge`. Edges are pairs of a vertex and a direction in the
former and triples in the latter. -/
theorem dual_eq (e : Edge L) :
    dual e = pointReflection L ((Equiv.prodAssoc _ _ _).symm
      (ToricCode.dualEdge L (Equiv.prodAssoc _ _ _ e))) := by
  obtain ⟨⟨x, y⟩, i⟩ := e
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> fin_cases i <;>
    simp [dual, pointReflection, ToricCode.dualEdge, sub_eq_add_neg, add_comm]

/-- **The dual chains agree**: the dual chain `ToricCode.dualEquiv L z` of a chain `z` is the point
reflection of its dual chain `Published.ToricCode.dualChain L z`. Edges are pairs of a vertex and a
direction in the former and triples in the latter. -/
theorem dualEquiv_eq (z : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    _root_.ToricCode.dualEquiv L z ∘ pointReflection L =
      ToricCode.dualChain L z ∘ Equiv.prodAssoc _ _ _ := by
  funext e
  obtain ⟨e, rfl⟩ := (((Equiv.prodAssoc _ _ _).trans (ToricCode.dualEdge L)).trans
    (Equiv.prodAssoc _ _ _).symm).surjective e
  refine (congrArg (fun d => z (Equiv.prodAssoc _ _ _ (dual d))) (dual_eq e).symm).trans ?_
  rw [dual_dual]
  exact congrArg z ((ToricCode.dualEdge L).symm_apply_apply _).symm

/-- The dual edges `TorusChain.dual` and `Published.ToricCode.dualEdge` have the same names only on
the lattice with one vertex. -/
theorem dual_eq_dualEdge_iff :
    (∀ e : Edge L, dual e = (Equiv.prodAssoc _ _ _).symm
      (ToricCode.dualEdge L (Equiv.prodAssoc _ _ _ e))) ↔ L = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · have h0 : (-0 : ZMod L) = 0 - 1 := congrArg (fun e => e.1.2) (h ((0, 0), 0))
    rw [neg_zero, zero_sub, eq_comm, neg_eq_zero] at h0
    exact ZMod.subsingleton_iff.1 (subsingleton_of_zero_eq_one h0.symm)
  · rintro rfl ⟨v, i⟩
    refine Prod.ext (Subsingleton.elim _ _) ?_
    fin_cases i <;> rfl

end Published.Links.ToricCode
