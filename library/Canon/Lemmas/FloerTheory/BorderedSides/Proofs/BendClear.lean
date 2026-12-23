/-
A bend of a placed side moved clear of the chart and the curves of the diagram.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Confluence
import Canon.Lemmas.BorderedFloer.DomainFiniteness
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.BendAdmissible

/-!
# Bends clear of a diagram

A bend of a side with connected frontier is moved, keeping the side, to a point of any open piece
of the frontier and shrunk there.  For a bordered diagram the piece is taken along the ray of the
basepoint outside five eighths of the chart at the puncture: off all curves, in the region of the
basepoint of the diagram with half the chart and off that half.

## Main results

* `FloerTheory.BorderedSides.exists_clearBend`: the bend in an open piece of the frontier.
* `FloerTheory.BorderedSides.exists_openPiece`: the piece for a bordered diagram.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Function Canon Canon.BirthModel Bridge.Stable

noncomputable section

namespace FloerTheory.BorderedSides

variable {P : Type*} [TopologicalSpace P] [T2Space P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] {S : Type*} [TopologicalSpace S] [PreconnectedSpace S]
  {U V : Set P} {e : S → P}

/-- A bend of a side whose frontier is an embedded connected surface is moved to one whose chart
meets the surface in a given open piece only. -/
theorem exists_clearBend (he : Topology.IsEmbedding e) (hr : range e = frontier U)
    (hU : IsLocallyFlat U) (hUV : IsBend U V) {W : Set S} (hW : IsOpen W) (hWn : W.Nonempty) :
    ∃ (V' : Set P) (ψ : OpenPartialHomeomorph P Space),
      ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ P ∧ closedBall 0 128 ⊆ ψ.target ∧
      (∀ y ∈ ψ.source, (y ∈ U ↔ flat 1 (-1) (ψ y) < 0) ∧
        (y ∈ V' ↔ height 1 (-1) 0 (ψ y) < 0)) ∧
      (∀ y ∉ ψ.source, (y ∈ V' ↔ y ∈ U)) ∧ (∀ a, e a ∈ ψ.source → a ∈ W) ∧
      Sutured.Moves.IsCompactlyMovable V' V := by
  obtain ⟨x, hx⟩ := hWn
  have hflat : IsFlatSide U :=
    ⟨hr ▸ (isPreconnected_range he.continuous), hU⟩
  obtain ⟨ψ, hψ, hball, hin, hout⟩ := hUV
  have h0 : (0 : Space) ∈ ψ.target := hball (mem_closedBall_self (by norm_num))
  have hp : ψ.symm 0 ∈ frontier U :=
    (mem_frontier_iff_flat hψ (fun z hz => (hin z hz).1) (ψ.map_target h0)).2
      (by rw [ψ.right_inv h0]; simp [flat])
  -- the centre is moved to the piece, and the ball first shrunk into what goes near it
  obtain ⟨g, hg, hgx⟩ := exists_isMove_apply_eq hflat hp (hr ▸ mem_range_self x)
  obtain ⟨O, hO, hOW⟩ := he.isInducing.isOpen_iff.1 hW
  obtain ⟨δ, hδ, hδt⟩ :=
    (isCompact_closedBall (0 : Space) 128).exists_cthickening_subset_open ψ.open_target hball
  rw [cthickening_closedBall hδ.le (by norm_num)] at hδt
  obtain ⟨k, hk, hkN, -, -⟩ := exists_isMove_shrink hψ (by linarith : (0 : ℝ) ≤ δ + 128) hδt
    (fun z hz => (hin z hz).1) (N := g ⁻¹' O) (g.continuous.continuousAt.preimage_mem_nhds
      (hO.mem_nhds (by rw [hgx]; exact hOW.symm.subset hx)))
  set h := k.trans g
  have hh : IsMove U h := hk.trans hg
  set ψ₀ := ψ.restrOpen (ψ.source ∩ ψ ⁻¹' ball 0 (δ + 128))
    (ψ.isOpen_inter_preimage isOpen_ball)
  set ψ' := h.symm.toHomeomorph.toOpenPartialHomeomorph.trans ψ₀
  have hmem : ∀ (A : Set P) (y : P), y ∈ h '' A ↔ h.symm y ∈ A := fun A y =>
    ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ (h.symm_apply_apply z).symm ▸ hz,
      fun hy => ⟨_, hy, h.apply_symm_apply y⟩⟩
  have hsrc : ∀ y, y ∈ ψ'.source ↔ h.symm y ∈ ψ.source ∧ ‖ψ (h.symm y)‖ < δ + 128 := fun y => by
    simp [ψ', ψ₀]
  refine ⟨h '' V, ψ', ψ'.mem_maximalAtlas_of_contMDiffOn ?_ ?_, fun y hy => ?_, fun y hy => ?_,
    fun y hy => ?_, fun a ha => ?_, (hh.2 V).symm⟩
  · exact ((contMDiffOn_of_mem_maximalAtlas hψ).comp h.symm.contMDiff.contMDiffOn
      fun y hy => ((hsrc y).1 hy).1)
  · exact h.contMDiff.comp_contMDiffOn
      ((contMDiffOn_symm_of_mem_maximalAtlas hψ).mono fun y hy => hy.1.1)
  · have hyt : y ∈ ψ.target := hball hy
    rw [mem_closedBall_zero_iff] at hy
    refine ⟨⟨hyt, ψ.map_target hyt, ?_⟩, mem_univ _⟩
    rw [mem_preimage, ψ.right_inv hyt, mem_ball_zero_iff]
    linarith
  · obtain ⟨hys, -⟩ := (hsrc y).1 hy
    refine ⟨?_, ?_⟩
    · rw [← hh.1, hmem]
      exact (hin _ hys).1
    · rw [hmem]
      exact (hin _ hys).2
  · rw [show y ∈ U ↔ h.symm y ∈ U by conv_lhs => rw [← hh.1, hmem], hmem]
    by_cases hys : h.symm y ∈ ψ.source
    · refine mem_iff_of_notMem_core hin hout fun _ => ?_
      by_contra! hlt
      exact hy ((hsrc y).2 ⟨hys, by linarith⟩)
    · exact hout _ hys
  · obtain ⟨hys, hlt⟩ := (hsrc _).1 ha
    have hk' : k (h.symm (e a)) ∈ g ⁻¹' O :=
      hkN ⟨_, ⟨ψ (h.symm (e a)), mem_closedBall_zero_iff.2 hlt.le, ψ.left_inv hys⟩, rfl⟩
    have hga : g (k (h.symm (e a))) = e a := h.apply_symm_apply (e a)
    rw [mem_preimage, hga] at hk'
    exact hOW.subset hk'

open BorderedFloer FloerTheory.BorderedMoves

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- An open piece of a bordered diagram for a stabilisation of the diagram with half the chart:
off the curves and five eighths of the chart, in the region of the basepoint. -/
theorem exists_openPiece : ∃ W : Set H.Surface, IsOpen W ∧ W.Nonempty ∧
    W ⊆ (shrunk H).baseRegion ∧ Disjoint W (H.alphaSet ∪ H.betaSet) ∧
    Disjoint W (H.endChart.symm '' closedBall 0 (5 / 8)) := by
  have hball : ∀ r ∈ Ioo (0 : ℝ) 1, (r : ℂ) ∈ H.endChart.target := fun r hr => by
    rw [H.endChart_spec.2.2.1, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have hoff : H.baseRay ⊆ (H.alphaSet ∪ H.betaSet)ᶜ := fun a ha hab => by
    obtain ⟨has, haα⟩ := DomainFiniteness.baseRay_subset H ha
    rcases hab with h | h
    · exact haα h
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (H.circle_spec.1 j).2 hj has
  set a₀ := H.endChart.symm ((3 / 4 : ℝ) : ℂ)
  set a₁ := H.endChart.symm ((1 / 2 * (1 / 2) : ℝ) : ℂ)
  have ha₀ : a₀ ∈ H.baseRay := ⟨3 / 4, by norm_num, rfl⟩
  have hray : IsPreconnected H.baseRay :=
    isPreconnected_Ioo.image _ (H.endChart.continuousOn_symm.comp
      Complex.continuous_ofReal.continuousOn hball)
  have hcomp : connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a₁ =
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a₀ :=
    connectedComponentIn_eq (hray.subset_connectedComponentIn
      (show a₁ ∈ H.baseRay from ⟨1 / 2 * (1 / 2), by norm_num, rfl⟩) hoff ha₀)
  have hclosed : IsClosed (H.alphaSet ∪ H.betaSet) :=
    (DomainFiniteness.isClosed_alphaSet H).union (DomainFiniteness.isClosed_betaSet H)
  have hdisc : IsClosed (H.endChart.symm '' closedBall 0 (5 / 8)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (H.endChart.continuousOn_symm.mono
      (H.endChart_spec.2.2.1 ▸ closedBall_subset_ball (by norm_num)))).isClosed
  have : LocallyConnectedSpace H.Surface := ChartedSpace.locallyConnectedSpace ℂ H.Surface
  refine ⟨connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a₀ \
      H.endChart.symm '' closedBall 0 (5 / 8),
    (hclosed.isOpen_compl.connectedComponentIn).sdiff hdisc,
    ⟨a₀, mem_connectedComponentIn (hoff ha₀), ?_⟩, fun a ha => ?_,
    disjoint_left.2 fun a ha => connectedComponentIn_subset _ _ ha.1,
    disjoint_sdiff_left⟩
  · rintro ⟨z, hz, hza⟩
    have hzt : z ∈ H.endChart.target :=
      H.endChart_spec.2.2.1 ▸ closedBall_subset_ball (by norm_num) hz
    rw [H.endChart.symm.injOn hzt (hball _ (by norm_num)) hza, mem_closedBall_zero_iff,
      Complex.norm_real] at hz
    norm_num at hz
  · refine mem_iUnion₂.2 ⟨a₁, ⟨1 / 2, by norm_num, ?_⟩, hcomp ▸ ha.1⟩
    refine (H.shrunkChart_symm_apply half_mem_Ioc.1.ne' _).trans ?_
    simp only [a₁, Complex.ofReal_mul]

end FloerTheory.BorderedSides

end
