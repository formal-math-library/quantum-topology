import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Basic

/-!
# Twisted gauge transformations are gauge transformations

* `FurtherProofs.PropertyP.mem_closed_gaugeGroup`: twisted gauge transformations are gauge
  transformations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

variable {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- Twisted gauge transformations are gauge transformations. -/
theorem mem_closed_gaugeGroup {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup (𝓡 3) q) :
    u ∈ InstantonFloer.Closed.gaugeGroup M := ⟨hu.1, hu.2.1⟩

end FurtherProofs.PropertyP
