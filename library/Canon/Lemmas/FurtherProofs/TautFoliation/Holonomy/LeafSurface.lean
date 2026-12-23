/-
The leaves of a foliation with a flow atlas are smooth surfaces.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafTopology
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowAtlas
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The leaves as smooth surfaces

The charts of a flow atlas are smooth along the leaves, so the leaves are smooth surfaces.

## Main results

* `IsFlowAtlas.exists_isManifold`
-/

open Set Filter Topology Topology.Pseudogroup FurtherProofs.GraphManifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation

universe u

variable {M : Type u} [TopologicalSpace M] {F : CodimensionFoliation 3 1 M}
  {S : Set (OpenPartialHomeomorph M (Plane × Line))}

open Leafwise in
/-- **The leaves are smooth surfaces.**  The first coordinates of the charts of a flow atlas are
smooth charts of the leaves. -/
theorem IsFlowAtlas.exists_isManifold (hS : IsFlowAtlas F S) :
    ∃ _ : ChartedSpace Plane (Leafwise F), IsManifold 𝓘(ℝ, Plane) ∞ (Leafwise F) ∧
      ∀ z : M, ∃ φ ∈ S, z ∈ φ.source ∧ ∀ w, chartAt Plane (of F z) (of F w) = (φ w).1 := by
  choose φ hφ hz using hS.exists_mem_source
  let : ChartedSpace Plane (Leafwise F) :=
    { atlas := range fun p : S × Line => chart (hS.subset p.1.2) p.2
      chartAt z := chart (hS.subset (hφ ((of F).symm z))) (φ ((of F).symm z) ((of F).symm z)).2
      mem_chart_source z := ⟨hz _, rfl⟩
      chart_mem_atlas z := ⟨(⟨_, hφ _⟩, _), rfl⟩ }
  refine ⟨this, isManifold_of_contDiffOn _ _ _ ?_, fun z => ⟨φ z, hφ z, hz z, fun w => rfl⟩⟩
  rintro _ _ ⟨⟨φ, c⟩, rfl⟩ ⟨⟨ψ, d⟩, rfl⟩ v ⟨⟨h1, h2⟩, -⟩
  obtain ⟨τ, g, hτ, -, -, he⟩ := hS.eventually_eq φ φ.2 ψ ψ.2 (v, c) ⟨h1, h2.1⟩
  have h3 : ContinuousAt (fun w : Plane => (w, c)) v := by fun_prop
  exact (hτ.congr_of_eventuallyEq <| (h3.eventually he).mono fun w hw =>
    congrArg Prod.fst hw).contDiffWithinAt

end FurtherProofs.TautFoliation
