/-
The velocity of a point under a push of a surface.
-/
import Canon.Lemmas.FloerAnalysis.IND.Push

/-!
# Lines of a push

A push of a surface along a field moves each point on a line whose first velocity is the field.

## Main results

* `FurtherNotions.TriangleChern.hasDerivAt_push`: the velocity of the line is the field.
-/

noncomputable section

open Filter FloerAnalysis FloerAnalysis.TransverseField
open scoped Manifold ContDiff Topology

namespace FurtherNotions.TriangleChern

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {Φ : ℝ → S → S}
  {V : S → ℂ}

/-- The velocity of the line of a point under a push is the field at the point. -/
theorem hasDerivAt_push (hΦ : IsPush Φ V) (p : S) :
    HasDerivAt (fun t => chartAt ℂ p (Φ t p)) (V p) 0 := by
  have hp : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  obtain ⟨W, H, hW, h0, -, hH, he, hV⟩ := hΦ.exists_quotient _
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p)
  have hline : Tendsto (fun t : ℝ => (t, p)) (𝓝 0) (𝓝 (0, p)) :=
    (Continuous.prodMk_left p).tendsto 0
  have hlim : Tendsto (fun t : ℝ => H (t, p)) (𝓝[≠] 0) (𝓝 (V p)) := by
    rw [← component_chartAt V p, ← hV p hp]
    exact ((hH.continuousAt (hW.mem_nhds (h0 p hp))).tendsto.comp hline).mono_left
      nhdsWithin_le_nhds
  refine hasDerivAt_iff_tendsto_slope.2 (hlim.congr' ?_)
  filter_upwards [nhdsWithin_le_nhds (hline.eventually_mem (hW.mem_nhds (h0 p hp))),
    self_mem_nhdsWithin] with t ht ht0
  rw [slope_def_module, hΦ.apply_zero, he _ ht, sub_zero, inv_smul_smul₀ ht0]

end FurtherNotions.TriangleChern

end
