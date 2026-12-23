/-
The branch points of the stable maps in the chart of a graph.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ChartMap
import Canon.Lemmas.GromovWitten.VirtualClass.GraphBranch
import Canon.Lemmas.GromovWitten.VirtualClass.VertexModelLaws

/-!
# The branch points in the chart of a graph

A stable map in the chart of a graph has over the unit disc the branch points of the vectors at the
vertices over `0`, and over the outside the inverses of those at the vertices over `∞`.

## Main results

* `GromovWitten.FixedMaps.IsChartMap.branchPoints_eq`
-/

open GromovWitten.TorusKnotBrane Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d a b e : ℕ} {Γ : FixedGraph g d 0 a b e} {hd : 0 < d} {y : GraphChart Γ hd}
  {f : StableMap g 0 d}

/-- **The branch points of a stable map in the chart** are those of the vectors over `0` and the
inverses of those over `∞`. -/
theorem IsChartMap.branchPoints_eq (h : IsChartMap y f) : branchPoints f.curve f.toFun =
      (∑ v, (graphModel Γ hd (.inl v)).branch (y.1 (.inl v))).map ((↑) : ℂ → OnePoint ℂ) +
        (∑ v, (graphModel Γ hd (.inr v)).branch (y.1 (.inr v))).map fun z : ℂ => sphereInv z := by
  obtain ⟨P, t, R, D, j, hR, hP, hD, -, hf⟩ := h
  exact hf.branchPoints_eq hR hD (B := fun v => (graphModel Γ hd v).branch (y.1 v)) fun v =>
    (isComplete_graphModel hd).branchPoints_eq (hP v)

end GromovWitten.FixedMaps
