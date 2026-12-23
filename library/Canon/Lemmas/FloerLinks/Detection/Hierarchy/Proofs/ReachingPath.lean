/-
Lemmas only: reaching rims along paths of sheets.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.ReachingRim
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.SheetPath

/-!
# Reaching rims along paths of sheets

A motion that follows a path of sheets takes the rim to the rim, keeps the sutures, both parts of
the edge and, next to the rim, the sides of the sheet.  So a reaching rim stays one along a path of
sheets, and so does meeting the edge.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N} {Φ : ℝ → N → ℂ}

/-- **A reaching rim, and meeting the edge, at the start of a path of sheets hold at its end.** -/
theorem IsSheetPath.hasReachingRim_one (h : P.IsSheetPath Φ) :
    (P.HasReachingRim (Φ 0) → P.HasReachingRim (Φ 1)) ∧
      (P.MeetsEdge (Φ 0) → P.MeetsEdge (Φ 1)) := by
  obtain ⟨r, -, -, -, -, hr⟩ := h.isSheetFamily.exists_endMotion isOpen_univ (subset_univ _)
  obtain ⟨hsets, hsheet, hsides⟩ := hr 1 ⟨zero_le_one, le_rfl⟩
  simp only [Real.smoothTransition.one, Real.smoothTransition.zero] at hsheet hsides
  set e := r 1
  have hedge : e ⁻¹' P.edge = P.edge := hsets.edge_eq
  have hsut : e ⁻¹' P.sutures = P.sutures := hsets.sutures_eq
  have hsheet' : e ⁻¹' P.sheet (Φ 1) = P.sheet (Φ 0) := Set.ext hsheet
  have hrim : e ⁻¹' P.rim (Φ 1) = P.rim (Φ 0) := by
    have hr : ∀ φ, P.rim φ = P.sheet φ ∩ P.edge := fun φ => Set.ext fun x =>
      ⟨fun hx => ⟨⟨(hx.1 : P.height x = 0).ge, hx.2⟩, hx.1⟩, fun hx => ⟨hx.2, hx.1.2⟩⟩
    rw [hr, hr, preimage_inter, hedge, hsheet']
  have heq : ∀ s : Set N, e '' (e ⁻¹' s) = s := fun s =>
    image_preimage_eq s e.toEquiv.surjective
  refine ⟨fun hreach a ha W hW hne hpos => ?_, fun hm y hy => ?_⟩
  · have hsign : ∀ x ∈ P.edge, (0 < a * P.sign (e x) ↔ 0 < a * P.sign x) ∧
        (0 ≤ a * P.sign (e x) ↔ 0 ≤ a * P.sign x) := fun x hx => by
      have h₁ : 0 < P.sign (e x) ↔ 0 < P.sign x := hsets.sign_pos_iff hx
      have h₂ : P.sign (e x) < 0 ↔ P.sign x < 0 := hsets.sign_neg_iff hx
      rcases ha with rfl | rfl
      · simp only [one_mul]
        exact ⟨h₁, by rw [← not_lt, ← not_lt, h₂]⟩
      · simp only [neg_mul, one_mul, neg_pos, neg_nonneg]
        exact ⟨h₂, by rw [← not_lt, ← not_lt, h₁]⟩
    obtain ⟨x, hxW, hx⟩ := hreach a ha (e ⁻¹' W)
      ⟨hrim ▸ preimage_mono hW.1, hW.2.1.preimage e.continuous,
        by rw [← hrim, ← preimage_sdiff]; exact hW.2.2.preimage e.continuous⟩
      (hne.preimage e.toEquiv.surjective) fun x hx => by
        have hxe : x ∈ P.edge := hedge ▸ (show e x ∈ P.edge from (hW.1 hx).1)
        exact (hsign x hxe).1.1 (hpos _ hx)
    refine ⟨e x, hxW, ?_⟩
    have hxr : x ∈ P.rim (Φ 0) := hrim ▸ (show e x ∈ P.rim (Φ 1) from hW.1 hxW)
    rw [eventually_nhdsWithin_iff]
    have hmap : map e (𝓝 x) = 𝓝 (e x) := e.toHomeomorph.map_nhds_eq x
    rw [← hmap, eventually_map]
    filter_upwards [eventually_nhdsWithin_iff.1 hx, hsides x hxr] with y hy hy' hye
    have hyE : y ∈ P.edge := hedge ▸ (show e y ∈ P.edge from hye.1)
    obtain ⟨z, hz, hj⟩ := hy ⟨hyE, by
      obtain ⟨h₁, h₂⟩ := hy' hyE
      rcases ha with rfl | rfl
      · simpa using h₁.1 (by simpa using hye.2)
      · simpa using h₂.1 (by simpa using hye.2)⟩
    refine ⟨e z, show z ∈ e ⁻¹' P.sutures from hsut.symm ▸ hz, (hj.map e.continuous).mono ?_⟩
    rintro _ ⟨w, ⟨⟨hwe, hws⟩, hwW⟩, rfl⟩
    exact ⟨⟨(show w ∈ e ⁻¹' P.edge from hedge.symm ▸ hwe), (hsign w hwe).2.2 hws⟩, hwW⟩
  · obtain ⟨x, rfl⟩ := e.toEquiv.surjective y
    have hx : x ∈ P.sheet (Φ 0) := hsheet' ▸ (show x ∈ e ⁻¹' P.sheet (Φ 1) from hy)
    obtain ⟨z, hzC, hzE⟩ := hm x hx
    refine ⟨e z, ?_, show z ∈ e ⁻¹' P.edge from hedge.symm ▸ hzE⟩
    have : e '' connectedComponentIn (P.sheet (Φ 0)) x ⊆
        connectedComponentIn (P.sheet (Φ 1)) (e x) := by
      refine (isPreconnected_connectedComponentIn.image _ e.continuous.continuousOn).subset_connectedComponentIn
        ⟨x, mem_connectedComponentIn hx, rfl⟩ ?_
      rw [← heq (P.sheet (Φ 1)), hsheet']
      exact image_mono (connectedComponentIn_subset _ _)
    exact this ⟨z, hzC, rfl⟩

end Canon.Sutured.Piece
