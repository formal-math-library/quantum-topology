/-
Lemmas of `Diagram`, with lighter imports.
-/
import Canon.Lemmas.FloerAnalysis.OneHandle.TorusModel

/-!
# The diagram of a one-handle

The lemmas of `FloerAnalysis.OneHandle.Diagram` that the proofs of the Floer groups use.

## Main results

* `FloerAnalysis.OneHandle.notMem_torusCoord_source_of_mem_core'`
-/

open Set Metric Topology

open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.OneHandle

open Stab BoundaryCoordinates HeegaardFloer

/-- The band misses the coordinate at the puncture, pointwise. -/
theorem notMem_torusCoord_source_of_mem_core' {q : AngleTorus} (hq : q ∈ handleCore) :
    q ∉ (torusCoordinates.coord 0).source :=
  fun h => Set.disjoint_left.1 disjoint_torusCoord_source_handleCore h hq

end FloerAnalysis.OneHandle
