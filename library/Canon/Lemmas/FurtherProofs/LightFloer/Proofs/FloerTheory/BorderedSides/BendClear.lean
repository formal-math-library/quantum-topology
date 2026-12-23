/-
Lemmas of `BendClear`, with lighter imports.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Confluence
import Mathlib.Order.CompletePartialOrder

/-!
# Bends clear of a diagram

The lemmas of `FloerTheory.BorderedSides.Proofs.BendClear` that the proofs of the Floer groups use.

## Main results

* `FloerTheory.BorderedSides.exists_clearBend'`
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
theorem exists_clearBend' (he : Topology.IsEmbedding e) (hr : range e = frontier U)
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

end FloerTheory.BorderedSides

end
