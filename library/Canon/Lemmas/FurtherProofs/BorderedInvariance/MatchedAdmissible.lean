/-
Provincial admissibility along identifications that are smooth off the punctures.
-/
import Canon.Lemmas.Manifold3.DiagramTransport
import Canon.Lemmas.FurtherProofs.BorderedGlue.Shrunk
import Canon.Lemmas.FurtherProofs.BorderedInvariance.EndMatch

/-!
# Admissibility along identifications

An identification of two bordered diagrams carries small discs at the puncture into the chart, so
it carries the domains that vanish next to the puncture to such domains, and provincial
admissibility with them.

## Main results

* `FurtherProofs.BorderedInvariance.EndMatch.isProvinciallyAdmissible`: the statement.
-/

open scoped Topology
open Set Filter Metric Function BorderedFloer

noncomputable section

namespace FurtherProofs.BorderedInvariance.EndMatch

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}

/-- **Identified diagrams are provincially admissible together.** -/
theorem isProvinciallyAdmissible (e : EndMatch H H') (h : H.IsProvinciallyAdmissible) :
    H'.IsProvinciallyAdmissible := by
  have hA : e.map '' H.alphaSet = H'.alphaSet := by
    simp only [AnalyticBorderedDiagram.alphaSet, image_union, image_singleton, e.map_puncture,
      image_iUnion, e.alpha_image, e.arc_image]
    congr 2
    exact e.alphaPerm.surjective.iUnion_comp fun i => range (H'.alpha i)
  have hB : e.map '' H.betaSet = H'.betaSet := by
    simp only [AnalyticBorderedDiagram.betaSet, image_iUnion, e.beta_image]
    exact e.betaPerm.surjective.iUnion_comp fun j => range (H'.beta j)
  have hinj : Injective ⇑e.map := e.map.injective
  intro n hn hend hpos
  -- a small disc goes into the chart
  obtain ⟨hp, hp0, ht, -, -⟩ := H.endChart_spec
  have h0 : H.endChart.symm 0 = H.puncture := by rw [← hp0, H.endChart.left_inv hp]
  have hnhds : (fun z => e.map (H.endChart.symm z)) ⁻¹' H'.endChart.source ∈ 𝓝 (0 : ℂ) :=
    (e.map.continuous.continuousAt.comp (H.endChart.continuousAt_symm (by simp [ht])))
      |>.preimage_mem_nhds (H'.endChart.open_source.mem_nhds (by
        rw [comp_apply, h0, e.map_puncture]; exact H'.endChart_spec.1))
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hnhds
  have hper : Manifold3.IsPeriodicDomain univ H.alphaSet H.betaSet (e.map ⁻¹' H'.baseRay)
      (n ∘ e.map) :=
    Manifold3.IsPeriodicDomain.comp e.map.isEmbedding (by
      show Manifold3.IsPeriodicDomain (e.map '' univ) (e.map '' H.alphaSet) (e.map '' H.betaSet)
        (e.map '' (e.map ⁻¹' H'.baseRay)) n
      rw [image_univ, e.map.surjective.range_eq, hA, hB, image_preimage_eq _ e.map.surjective]
      exact hn)
  have hnear : ∀ a ∈ H.endChart.source \ H.alphaSet, n (e.map a) = 0 :=
    BorderedGlue.eq_zero_of_forall_small H (t := min ε 1)
      ⟨lt_min hε one_pos, min_le_right _ _⟩ hper.1 fun b ⟨z, hz, hzb⟩ hba =>
        hend _ ⟨hzb ▸ hsub (ball_subset_ball (min_le_left _ _) hz),
          fun h' => hba (by rw [← hA] at h'; exact hinj.mem_set_image.1 h')⟩
  have hzero := h (n ∘ e.map)
    ⟨hper.1, fun a hab => hnear a (DomainFiniteness.baseRay_subset H hab), hper.2.2⟩ hnear
    fun y hy => hpos _ (by rwa [← hA, ← hB, ← image_union, hinj.mem_set_image])
  intro y hy
  obtain ⟨x, rfl⟩ := e.map.surjective y
  exact hzero x (by rwa [← hA, ← hB, ← image_union, hinj.mem_set_image] at hy)

end FurtherProofs.BorderedInvariance.EndMatch

end
