/-
The corner data of a diagram for the pieces of a trisection.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.OpenedPiece

/-!
# The corner of a piece in the model

A piece of a trisection with a sector tube is the model with a corner along the surface in the
sense of `Trisection.IsDiagramOf`: the opened piece is the model, and the bending of the tube
closes it.

* `HandleCalculus.IsSectorTube.exists_cornerData`.
-/

open Set Function Topology Filter Trisection Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  {T : Fin 3 → Set M} {Φ : S × EuclideanSpace ℝ (Fin 2) → M} {c : Fin 3} {k : ℕ}
  {f : EuclideanSpace ℝ (Fin 4) → M}

/-- **The corner data.**  A map of the model onto a piece and a sector tube give a map of the
model onto the piece and a map of the half disc over the surface into the model which the first
closes to the sector in the tube. -/
theorem IsSectorTube.exists_cornerData (h : IsSectorTube T Φ) (hf : IsPieceMap T c k f) :
    ∃ (F : EuclideanSpace ℝ (Fin 4) → M)
      (e : S × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)),
      ContinuousOn F (model k) ∧ InjOn F (model k) ∧ F '' model k = T c ∧
      IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ F (model k \ e '' (univ ×ˢ {0})) ∧
      IsLocalDiffeomorphOn ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ e (univ ×ˢ halfDisc) ∧
      InjOn e (univ ×ˢ halfDisc) ∧
      (∀ x w, w ∈ halfDisc → e (x, w) ∈ model k ∧
        (e (x, w) ∈ frontier (model k) ↔ w 1 = 0)) ∧
      ∀ x r θ, 0 ≤ r → r < 1 → 0 ≤ θ → θ ≤ π →
        F (e (x, Trisection.polar r θ)) =
          Φ (x, Trisection.polar r (2 * π * (c : ℝ) / 3 + 2 * θ / 3)) := by
  obtain ⟨g, hg, hgi, hgD⟩ := h.exists_openedPiece_map hf
  obtain ⟨U, hUo, hNU, hUi, hgU, hUg⟩ :=
    exists_isOpen_injOn_superset (Model.isCompact_model k) hg hgi
  set P := sectorFamily c
  have hinj := h.isOpenEmbedding.injective
  set e : S × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) :=
    fun z => invFunOn g U (Φ z)
  -- the half disc in the model
  have hhalf : ∀ z ∈ (univ : Set S) ×ˢ halfDisc, e z ∈ model k ∧ g (e z) = Φ z := fun z hz => by
    obtain ⟨q, hq, hqz⟩ : Φ z ∈ g '' model k :=
      hgD ▸ (mem_openedPiece_iff h.preimage_eq hinj c (y := z.1) hz.2.1.le).2 hz.2.2
    have : e z = q := by
      show invFunOn g U (Φ z) = q
      rw [← hqz]; exact hUi.leftInvOn_invFunOn (hNU hq)
    exact this ▸ ⟨hq, hqz⟩
  refine ⟨tubeBend Φ P ∘ g, e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_tubeBend P h.isOpenEmbedding).comp_continuousOn
      fun x hx => ((hg ⟨x, hx⟩).contMDiffAt.continuousAt).continuousWithinAt
  · exact fun x hx y hy he => hgi hx hy ((tubeBendHomeomorph P h.isOpenEmbedding).injective he)
  · rw [image_comp, hgD, openedPiece, image_preimage_eq]
    exact (tubeBendHomeomorph P h.isOpenEmbedding).surjective
  · rintro ⟨q, hq, hqe⟩
    have hcore : g q ∉ Φ '' (univ ×ˢ {0}) := by
      rintro ⟨z, hz, hzq⟩
      exact hqe ⟨z, hz, by
        show invFunOn g U (Φ z) = q
        rw [hzq]; exact hUi.leftInvOn_invFunOn (hNU hq)⟩
    exact IsLocalDiffeomorphAt.comp (𝓡 4) M (hg ⟨q, hq⟩)
      (isLocalDiffeomorphAt_tubeBend P h.isOpenEmbedding h.isLocalDiffeomorph hcore)
  · rintro ⟨z, hz⟩
    obtain ⟨hm, he⟩ := hhalf z hz
    obtain ⟨Θ, h1, h2⟩ := hUg _ (hNU hm)
    have ht : Φ z ∈ Θ.target := by rw [← he, h2 h1]; exact Θ.map_source h1
    have hsymm : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ Θ.symm (Φ z) := ⟨Θ.symm, ht, fun _ _ => rfl⟩
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡 4) (EuclideanSpace ℝ (Fin 4)) (h.isLocalDiffeomorph z) hsymm) ?_
    have hcont : ∀ᶠ z' in 𝓝 z, Φ z' ∈ Θ.toPartialEquiv '' (U ∩ Θ.source) :=
      h.isOpenEmbedding.continuous.continuousAt.eventually_mem
        ((Θ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (hUo.inter Θ.open_source)
          inter_subset_right).mem_nhds ⟨e z, ⟨hNU hm, h1⟩, (h2 h1).symm.trans he⟩)
    filter_upwards [hcont] with z' ⟨u, ⟨huU, hu⟩, he'⟩
    show Θ.symm (Φ z') = invFunOn g U (Φ z')
    symm
    rw [← he']
    exact (congrArg (invFunOn g U) (h2 hu).symm).trans
      ((hUi.leftInvOn_invFunOn huU).trans (Θ.left_inv hu).symm)
  · exact fun a ha b hb hab => hinj (by rw [← (hhalf a ha).2, hab, (hhalf b hb).2])
  · intro x w hw
    obtain ⟨hm, he⟩ := hhalf (x, w) ⟨mem_univ _, hw⟩
    refine ⟨hm, ?_⟩
    rw [(Model.isClosed_model k).frontier_eq]
    refine ⟨fun hfr => (not_lt.1 fun hpos => hfr.2 ?_).antisymm hw.2, fun h0 => ⟨hm, fun hi => ?_⟩⟩
    · -- the open half disc goes to the interior
      rw [mem_interior_iff_mem_nhds]
      have hnear : ∀ᶠ q in 𝓝 (e (x, w)), g q ∈ Φ '' (univ ×ˢ {v | ‖v‖ < 1 ∧ 0 < v 1}) :=
        (hUg _ (hNU hm)).contMDiffAt.continuousAt.eventually_mem
          ((h.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod
            ((isOpen_lt continuous_norm continuous_const).inter
              (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)))).mem_nhds
            ⟨(x, w), ⟨mem_univ _, hw.1, hpos⟩, he.symm⟩)
      filter_upwards [hnear, hUo.mem_nhds (hNU hm)] with q ⟨z, ⟨_, hz1, hz2⟩, hzq⟩ hqU
      obtain ⟨q', hq', hq'z⟩ : Φ z ∈ g '' model k :=
        hgD ▸ (mem_openedPiece_iff h.preimage_eq hinj c (y := z.1) hz1.le).2 hz2.le
      exact hUi (hNU hq') hqU (hq'z.trans hzq) ▸ hq'
    · -- the edge does not
      obtain ⟨Θ, h1, h2⟩ := hUg _ (hNU hm)
      have hV : g '' (interior (model k) ∩ Θ.source) ∈ 𝓝 (Φ (x, w)) := by
        rw [← he, (h2.mono inter_subset_right).image_eq, h2 h1]
        exact (Θ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
          (isOpen_interior.inter Θ.open_source) inter_subset_right).mem_nhds ⟨_, ⟨hi, h1⟩, rfl⟩
      have hpath : Tendsto (fun t : ℝ => Φ (x, w + t • EuclideanSpace.single 1 1)) (𝓝[<] 0)
          (𝓝 (Φ (x, w))) :=
        ((h.isOpenEmbedding.continuous.comp (continuous_const.prodMk
          (continuous_const.add (continuous_id.smul continuous_const)))).tendsto' 0 _
            (by simp)).mono_left nhdsWithin_le_nhds
      have hsmall : ∀ᶠ t : ℝ in 𝓝[<] 0, ‖w + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ < 1 :=
        (((continuous_const.add (continuous_id.smul continuous_const)).norm).tendsto' 0 ‖w‖
          (by simp)).mono_left nhdsWithin_le_nhds |>.eventually (eventually_lt_nhds hw.1)
      obtain ⟨t, ⟨q, ⟨hqi, -⟩, hq⟩, hlt, ht⟩ := ((hpath.eventually hV).and
        (hsmall.and (self_mem_nhdsWithin : Iio (0 : ℝ) ∈ 𝓝[<] 0))).exists
      have hmem : Φ (x, w + t • EuclideanSpace.single 1 1) ∈ openedPiece Φ T c :=
        hgD ▸ ⟨q, interior_subset hqi, hq⟩
      rw [mem_openedPiece_iff h.preimage_eq hinj c hlt.le] at hmem
      simp [h0] at hmem
      exact absurd hmem (not_le.2 ht)
  · intro x r θ hr hr1 hθ hθπ
    have hmem : Trisection.polar r θ ∈ halfDisc := ⟨by rw [norm_polar hr]; exact hr1,
      by simpa [Trisection.polar] using
        mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi hθ hθπ)⟩
    rw [comp_apply, (hhalf (x, Trisection.polar r θ) ⟨mem_univ _, hmem⟩).2,
      tubeBend_apply P hinj]
    rw [bendPlane_sectorFamily c ⟨hr, hr1.le⟩ ⟨hθ, hθπ⟩]

end HandleCalculus
