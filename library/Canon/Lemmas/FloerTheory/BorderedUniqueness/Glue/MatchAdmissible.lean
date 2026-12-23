/-
Provincial admissibility of matched diagrams.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.Matches
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Shrunk
import Canon.Lemmas.Manifold3.DiagramTransport

/-!
# Admissibility along matches

A match that carries all curves to curves carries the small discs at the puncture into the chart,
so it carries the domains that vanish next to the puncture to such domains, and provincial
admissibility with them.

## Main results

* `FloerTheory.BorderedUniqueness.Glue.isProvinciallyAdmissible_of_match`: matched diagrams.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function BorderedFloer FloerTheory.BorderedMoves

noncomputable section

namespace FloerTheory.BorderedUniqueness.Glue

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}

/-- **Matches keep provincial admissibility.** -/
theorem isProvinciallyAdmissible_of_match (e : SurfaceMatch H H') (ha : e.MatchesAlpha)
    (hb : e.MatchesBeta) (hc : e.MatchesArcs) (h : H.IsProvinciallyAdmissible) :
    H'.IsProvinciallyAdmissible := by
  obtain ⟨σ, hσ⟩ := ha
  obtain ⟨τ, hτ⟩ := hb
  have hA : e.map '' H.alphaSet = H'.alphaSet := by
    simp only [AnalyticBorderedDiagram.alphaSet, image_union, image_singleton, e.map_puncture,
      image_iUnion, hσ, show ∀ i, e.map '' range (H.arc i) = range (H'.arc i) from hc]
    congr 2
    exact σ.surjective.iUnion_comp fun i => range (H'.alpha i)
  have hB : e.map '' H.betaSet = H'.betaSet := by
    simp only [AnalyticBorderedDiagram.betaSet, image_iUnion, hτ]
    exact τ.surjective.iUnion_comp fun j => range (H'.beta j)
  have hinj : Injective ⇑e.map := e.map.injective
  have hsurj : Surjective ⇑e.map := e.map.surjective
  intro n hn hend hpos
  -- a small disc goes into the chart
  obtain ⟨hp, hp0, ht, -, -⟩ := H.endChart_spec
  have h0 : H.endChart.symm 0 = H.puncture := by rw [← hp0, H.endChart.left_inv hp]
  have hnhds : (fun z => e.map (H.endChart.symm z)) ⁻¹' H'.endChart.source ∈ 𝓝 (0 : ℂ) :=
    (e.map.continuous.continuousAt.comp (H.endChart.continuousAt_symm (by simp [ht])))
      |>.preimage_mem_nhds (H'.endChart.open_source.mem_nhds (by
        rw [comp_apply, h0, e.map_puncture]; exact H'.endChart_spec.1))
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hnhds
  set B : Set H.Surface := e.map ⁻¹' H'.baseRay
  have himg : e.map '' univ = univ := by rw [image_univ]; exact e.map.surjective.range_eq
  have hper : Manifold3.IsPeriodicDomain univ H.alphaSet H.betaSet B (n ∘ e.map) :=
    Manifold3.IsPeriodicDomain.comp e.map.toHomeomorph.isEmbedding (by
      show Manifold3.IsPeriodicDomain (e.map '' univ) (e.map '' H.alphaSet) (e.map '' H.betaSet)
        (e.map '' B) n
      rw [himg, hA, hB, image_preimage_eq _ hsurj]
      exact hn)
  have hnear : ∀ a ∈ H.endChart.source \ H.alphaSet, n (e.map a) = 0 :=
    eq_zero_of_forall_small H (t := min ε 1) ⟨lt_min hε one_pos, min_le_right _ _⟩ hper.1
      fun b ⟨z, hz, hzb⟩ hba => hend _ ⟨hzb ▸ hsub (ball_subset_ball (min_le_left _ _) hz),
        fun h' => hba (by rw [← hA] at h'; exact hinj.mem_set_image.1 h')⟩
  have hzero := h (n ∘ e.map)
    ⟨hper.1, fun a hab => hnear a (DomainFiniteness.baseRay_subset H hab), hper.2.2⟩ hnear
    fun y hy => hpos _ (by rwa [← hA, ← hB, ← image_union, hinj.mem_set_image])
  intro y hy
  obtain ⟨x, rfl⟩ := hsurj y
  exact hzero x (by rwa [← hA, ← hB, ← image_union, hinj.mem_set_image] at hy)

end FloerTheory.BorderedUniqueness.Glue

end
