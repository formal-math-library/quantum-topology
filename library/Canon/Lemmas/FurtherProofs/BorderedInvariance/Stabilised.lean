/-
Generic type A modules of stabilised diagrams.
-/
import Canon.Lemmas.BorderedFloer.Invariance.Stabilisation.Counts
import Canon.Lemmas.BorderedFloer.Invariance.Stabilisation.Pairs
import Canon.Lemmas.BorderedFloer.ModuleCategory.AInfinity
import Canon.Lemmas.FurtherProofs.BorderedInvariance.SmallMoves

/-!
# Stabilisations and generic modules

A generic structure of a diagram and one of its stabilisation in the region of the basepoint can be
chosen to agree off that region, where they have the same type A module.  So the generic modules of
the two diagrams are homotopy equivalent.

## Main results

* `FurtherProofs.BorderedGlue.HasGenericModule.isHomotopyEquivalent_of_baseStabilisation`: the
  equivalence.
-/

open scoped Manifold ContDiff Topology
open Set Filter BorderedFloer BorderedFloer.AnalyticBorderedDiagram HeegaardFloer ModuliTransport

namespace FurtherProofs.BorderedGlue

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}
  {M M' : AInfinityModule (borderedDGA Z)}

/-- Near the puncture the identification of a stabilisation is holomorphic. -/
theorem splitMap_of_subset_endChart (e : BaseStabilisation H H') {V : Set H.Surface}
    (hV : V ⊆ H.endChart.source) : SplitMap e.map V where
  subset := hV.trans e.source_endChart
  smooth := e.smooth
  smooth_symm := e.smooth_symm
  positive := e.positive
  mul_I a ha := by
    obtain ⟨-, -, -, h1, -⟩ := H.endChart_spec
    obtain ⟨-, -, -, -, h2⟩ := H'.endChart_spec
    have ht : H.endChart a ∈ H'.endChart.target := by
      rw [← e.chart_eq a (hV ha)]
      exact H'.endChart.map_source (e.chart_image ▸ mem_image_of_mem e.map (hV ha))
    have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (⇑e.map) a := by
      refine ((h2.mdifferentiableAt (H'.endChart.open_target.mem_nhds ht)).comp a
        (h1.mdifferentiableAt (H.endChart.open_source.mem_nhds (hV ha)))).congr_of_eventuallyEq ?_
      filter_upwards [H.endChart.open_source.mem_nhds (hV ha)] with b hb
      rw [Function.comp_apply, ← e.chart_eq b hb,
        H'.endChart.left_inv (e.chart_image ▸ mem_image_of_mem e.map hb)]
    exact ContinuousLinearMap.ext fun v => mfderiv_real_smul_I hd v

/-- **Stabilisation in the region of the basepoint** does not change the generic modules. -/
theorem HasGenericModule.isHomotopyEquivalent_of_baseStabilisation (h : HasGenericModule M H)
    (h' : HasGenericModule M' H')
    (hA : H.HoldsForGenericStructure fun J => ∃ M, H.IsTypeAModule J M)
    (e : BaseStabilisation H H') : M.IsHomotopyEquivalent M' := by
  have : T2Space H'.Surface := RiemannSurface.toT2Space
  obtain ⟨V, hV, hp, hcl⟩ := exists_splitRegion H
  have hVs : V ⊆ H.endChart.source := subset_closure.trans hcl
  have hcl' : closure (e.map '' V) ⊆ H'.endChart.source := by
    rw [← e.chart_image]
    exact (closure_minimal (image_mono subset_closure)
      (((isClosed_closure (s := V)).isCompact).image_of_continuousOn
        (e.map.continuousOn.mono (hcl.trans e.source_endChart))).isClosed).trans (image_mono hcl)
  have ho : IsOpen (e.map '' V) :=
    e.map.isOpen_image_of_subset_source hV (hVs.trans e.source_endChart)
  have hp' : H'.puncture ∈ e.map '' V := ⟨_, hp, e.map_puncture⟩
  obtain ⟨G₁, hG₁, hG₁d, hP₁⟩ := holdsForGenericStructure_and H h hA V hV hp hcl
  obtain ⟨G₂, hG₂, hG₂d, hP₂⟩ := h' (e.map '' V) ho hp' hcl'
  obtain ⟨J, hJ, J', hJ', hagree⟩ := exists_agree_of_dense (splitMap_of_subset_endChart e hVs)
    (BaseStabilisation.isCompact_compl_baseRegion H) (fun a ha => e.mem_source ha) hG₁ hG₁d hG₂
    hG₂d
  obtain ⟨h1, N, hN⟩ := hP₁ J hJ
  exact (h1 N hN).symm.trans (hP₂ J' hJ' N
    (e.isTypeAModule ⟨_, ho.mem_nhds hp', J'.2⟩ hagree hN))

end FurtherProofs.BorderedGlue
