/-
The feet of the orbits out of a source.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Collar

/-!
# The region of a source

In a linear chart at a source the orbits are rays, and all points of a ball come from the source.
The two graphs of the flow meet the ball in finitely many curves, which do not separate it, so the
feet of the orbits out of the source form a connected part of the surface between the graphs.

## Main results

* `FurtherProofs.TautFoliation.IsFlowCollar.isPreconnected_comingFrom`.
-/

noncomputable section

open Set Filter Function Metric Topology
open Canon (LinearZeroFlow ClosedOrientedManifold coordBox)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M}

/-- A source has a neighbourhood that comes from it and that the two graphs do not separate. -/
theorem exists_isPreconnected_diff_graphs {p : M.carrier} (hp : p ∈ H.zeros 0) :
    ∃ U ∈ 𝓝 p, (∀ x ∈ U, Tendsto (fun t => H.flow t x) atBot (𝓝 p)) ∧
      IsPreconnected (U \ (H.lowGraph ∪ H.highGraph)) := by
  obtain ⟨φ, hc, r, hr, hsub⟩ := H.exists_chart_box hp
  have hbox : ball (0 : EuclideanSpace ℝ (Fin 3)) r ⊆ coordBox r := fun y hy l =>
    (PiLp.norm_apply_le y l).trans (mem_ball_zero_iff.1 hy).le
  have hball : ball 0 r ⊆ φ.target := hbox.trans hsub
  refine ⟨φ.symm '' ball 0 r, ?_, ?_, ?_⟩
  · rw [φ.symm_image_eq_source_inter_preimage hball]
    refine inter_mem (φ.open_source.mem_nhds hc.mem_source) (φ.continuousAt hc.mem_source ?_)
    rw [hc.map_center]
    exact ball_mem_nhds 0 hr
  · rintro _ ⟨y, hy, rfl⟩
    refine (hc.tendsto_atBot_iff H.isFlow H.contMDiff_field hr hsub).2 ⟨0, ?_⟩
    rw [H.isFlow.map_zero, φ.right_inv (hball hy)]
    exact ⟨φ.map_target (hball hy), hbox hy, fun l hl =>
      absurd (Canon.morseSign_eq_neg_one_iff.1 hl) (by omega)⟩
  · obtain ⟨F, hF, hFsub⟩ := LinearZeroFlow.exists_orbits_lowGraph_union_highGraph H
    have := hF.countable.to_subtype
    have hK : IsPreconnected (ball 0 r \ φ.symm ⁻¹' (H.lowGraph ∪ H.highGraph)) := by
      refine Canon.Convex.isPreconnected_diff_curves (by simp) (convex_ball 0 r) isOpen_ball
        (δ := fun (y : F) t => φ (H.flow t y)) (s := fun y => {t | H.flow t y ∈ φ.source})
        (fun y t ht => ?_) fun y hy => ?_
      · exact ContMDiffAt.contDiffAt ((((contMDiffOn_of_mem_maximalAtlas hc.mem_atlas).contMDiffAt
          (φ.open_source.mem_nhds ht)).comp t
            (H.isFlow.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffAt).of_le
              (by simp))
      · obtain ⟨z, t, -, ht⟩ := mem_iUnion.1 (hFsub hy.1)
        have ht : H.flow t z = φ.symm y := ht
        refine mem_iUnion.2 ⟨z, t, ?_, (congrArg φ ht).trans (φ.right_inv (hball hy.2))⟩
        rw [mem_ofPred_eq, ht]
        exact φ.map_target (hball hy.2)
    convert hK.image φ.symm (φ.continuousOn_symm.mono (sdiff_subset.trans hball))
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      exact ⟨y, ⟨hy, hx⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hx⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hx⟩

namespace IsFlowCollar

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {C : X × ℝ → M.carrier}

/-- **The feet of the orbits out of a source are connected.** -/
theorem isPreconnected_comingFrom (hC : IsFlowCollar E H C) {p : M.carrier} (hp : p ∈ H.zeros 0) :
    IsPreconnected (comingFrom C p) := by
  obtain ⟨U, hU, hlim, hpre⟩ := exists_isPreconnected_diff_graphs hp
  have hind : IsInducing C := (IsOpenEmbedding.of_continuous_injective_isOpenMap
    hC.continuous hC.injective hC.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap).isInducing
  have he : C '' (C ⁻¹' U) = U \ (H.lowGraph ∪ H.highGraph) := by
    rw [image_preimage_eq_inter_range, hC.range_eq]
    rfl
  rw [← he, hind.isPreconnected_image] at hpre
  convert hpre.image Prod.fst continuousOn_fst
  ext z
  constructor
  · intro hz
    obtain ⟨t, ht⟩ := (hz.eventually_mem hU).exists
    exact ⟨(z, t), ht, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact hC.tendsto_atBot_iff.1 (hlim _ hw)

end IsFlowCollar

end FurtherProofs.TautFoliation
