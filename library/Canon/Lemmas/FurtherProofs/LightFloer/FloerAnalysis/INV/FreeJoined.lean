/-
Lemmas of `FreeJoined`, with lighter imports.
-/
import Canon.FloerAnalysis.Diagram

/-!
# Free stabilisations joined by admissible moves

The lemmas of `FloerAnalysis.INV.FreeJoined` that the proofs of the Floer groups use.

## Main results

* `FloerAnalysis.INV.marks'`
-/

open Set Function Metric Topology Filter

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

/-- The circles and basepoints of a diagram. -/
def marks' (X : PointedDiagram) : Set X.Surface :=
  (⋃ i, range (X.lower i)) ∪ (⋃ j, range (X.upper j)) ∪ range X.w

end FloerAnalysis.INV

end
