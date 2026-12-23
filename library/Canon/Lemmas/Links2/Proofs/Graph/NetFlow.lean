/-
The net flow of weights of the edges of a directed graph.
-/
import Canon.Other.Proofs.Lemmas.Combinatorics.IntegralFlows
import Canon.Published2.Graph.MatrixTree
import Mathlib.Data.Matrix.Mul

/-!
# The net flow out of the vertices of a directed graph

The proofs add up the weights of the edges out of a vertex and subtract those of the edges into it.
This is the product of the official incidence matrix of the directed graph with the weights.

## Main results

* `Published2.Links.NetFlow.netFlow_eq_sum`: for weights in an abelian group.
* `Published2.Links.NetFlow.netFlow_eq_mulVec`: for weights in a commutative ring.
-/

open Finset Published2.DirectedMultigraph

namespace Published2.Links.NetFlow

variable {E C R : Type*} [Fintype E] [DecidableEq C] (src tgt : E → C)

/-- The net flow `Canon.netFlow` of weights in any abelian group is their combination with the
entries of the incidence matrix. -/
theorem netFlow_eq_sum [AddCommGroup R] (g : E → R) (c : C) :
    Canon.netFlow src tgt g c = ∑ e, incidence ℤ src tgt c e • g e := by
  refine sum_congr rfl fun e _ => ?_
  rw [incidence, Matrix.of_apply]
  split_ifs <;> simp

/-- The net flow `Canon.netFlow` of weights in a commutative ring is the product of the incidence
matrix with the weights. -/
theorem netFlow_eq_mulVec [CommRing R] (g : E → R) :
    Canon.netFlow src tgt g = (incidence R src tgt).mulVec g := by
  refine funext fun c => sum_congr rfl fun e _ => ?_
  change _ = ((if src e = c then 1 else 0) - if tgt e = c then 1 else 0) * g e
  split_ifs <;> simp

end Published2.Links.NetFlow
