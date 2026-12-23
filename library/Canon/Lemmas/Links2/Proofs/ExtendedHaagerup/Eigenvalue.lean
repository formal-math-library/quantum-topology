import Canon.Lemmas.Links2.Proofs.ExtendedHaagerup.Graphs
import Canon.Published2.ExtendedHaagerup.Index

/-!
# The eigenvalue of the extended Haagerup graphs

The proofs call `β` the common eigenvalue of the two extended Haagerup graphs, the square root of
the index.  It is the official norm of both graphs, and the square root of the official index.

## Main results

* `Published2.Links.ExtendedHaagerup.graphNorm_eq_β`: the norms of the two graphs.
* `Published2.Links.ExtendedHaagerup.β_eq_sqrt_index`: the square root of the index.
-/

open SmallIndexSubfactors.ExtendedHaagerup

namespace Published2.Links.ExtendedHaagerup

/-- The first extended Haagerup graph of the proofs, with the vertex `0` as base, is the first graph
of the official extended Haagerup pair. -/
theorem pointedGraph_graph : pointedGraph graph (0 : Fin 14) = PointedGraph.extendedHaagerup := by
  refine pointedGraph_ext (V := Fin 14) (fun v w => ?_) rfl
  rw [pointedGraph_adj]
  revert v w
  decide +kernel

/-- The eigenvalue of the proofs is the official norm of both extended Haagerup graphs. -/
theorem graphNorm_eq_β : PointedGraph.extendedHaagerup.graphNorm = ENNReal.ofReal β ∧
    PointedGraph.extendedHaagerupDual.graphNorm = ENNReal.ofReal β :=
  ⟨pointedGraph_graph ▸ graphNorm_pointedGraph graph (0 : Fin 14), graphNorm_extendedHaagerupDual⟩

/-- The eigenvalue of the proofs is the square root of the official index of the extended Haagerup
subfactor. -/
theorem β_eq_sqrt_index : β = √Published2.ExtendedHaagerup.index := rfl

end Published2.Links.ExtendedHaagerup
