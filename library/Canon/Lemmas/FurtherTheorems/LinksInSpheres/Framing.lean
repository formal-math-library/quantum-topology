/-
Framings of glued surfaces.
-/
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.Lasagna.UnitBall.Image
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.FramingField
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.SurfaceGluing

/-!
# Framings of glued surfaces

Two framings that are the framing of one link near the common end make a framing of the glued
surface.

## Main results

* `FurtherTheorems.LinksInSpheres.isFraming_glued`: the framing of a glued surface.
-/

open scoped Manifold ContDiff EuclideanSpace Topology
open Set Function Filter Metric Manifold FoamCat Lasagna BordismB

noncomputable section

namespace FurtherTheorems.LinksInSpheres

variable {L M N : ClosedOrientedManifold 3} {W₁ : BordismB L M} {W₂ : BordismB M N}
  {W : BordismB L N} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}

/-- Two framings that are the framing of one link near the common end make a framing of the glued
surface. -/
theorem isFraming_glued (h : BordismB.IsGluing W₁ W₂ W j₁ j₂)
    {K : OrientedFramedLink (𝓡 3) M.carrier} {F₁ : OrientedSurface (𝓡∂ (3 + 1)) W₁.carrier}
    {F₂ : OrientedSurface (𝓡∂ (3 + 1)) W₂.carrier} {F : OrientedSurface (𝓡∂ (3 + 1)) W.carrier}
    (c₁ : IsProductNearEnd K W₁.outCollar (-1) F₁) (c₂ : IsProductNearEnd K W₂.inCollar 1 F₂)
    (hc : F.carrier = j₁ '' F₁.carrier ∪ j₂ '' F₂.carrier)
    (hf : F.frames = mapFrames j₁ F₁ ∪ mapFrames j₂ F₂)
    {N₁ : Set (TangentBundle (𝓡∂ (3 + 1)) W₁.carrier)}
    {N₂ : Set (TangentBundle (𝓡∂ (3 + 1)) W₂.carrier)} (h₁ : IsFraming F₁ N₁)
    (h₂ : IsFraming F₂ N₂) (f₁ : IsFramedNearEnd K W₁.outCollar N₁)
    (f₂ : IsFramedNearEnd K W₂.inCollar N₂) :
    IsFraming F (tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₁ '' N₁ ∪
      tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₂ '' N₂) := by
  obtain ⟨S₁, hc₁, -, hf₁, rfl⟩ := h₁
  obtain ⟨S₂, hc₂, -, hf₂, rfl⟩ := h₂
  obtain ⟨G₁, gc₁, -, gf₁, gn₁⟩ := S₁.exists_image (I' := 𝓡∂ (3 + 1)) uniqueMDiffOn_univ
    (subset_univ _) h.contMDiff_left.contMDiffOn h.injective_left.injOn
    fun x _ => by rw [mfderivWithin_univ]; exact h.injective_mfderiv_left x
  obtain ⟨G₂, gc₂, -, gf₂, gn₂⟩ := S₂.exists_image (I' := 𝓡∂ (3 + 1)) uniqueMDiffOn_univ
    (subset_univ _) h.contMDiff_right.contMDiffOn h.injective_right.injOn
    fun x _ => by rw [mfderivWithin_univ]; exact h.injective_mfderiv_right x
  rw [tangentMapWithin_univ] at gf₁ gf₂ gn₁ gn₂
  rw [hf₁] at gf₁
  rw [hf₂] at gf₂
  rw [hc₁] at gc₁
  rw [hc₂] at gc₂
  rw [← gn₁, ← gn₂]
  rw [← gc₁, ← gc₂] at hc
  rw [mapFrames, mapFrames, ← gf₁, ← gf₂] at hf
  have hβ := h.contMDiff_bicollar.mdifferentiable (by simp)
  set β := bicollar W₁ W₂ j₁ j₂
  obtain ⟨ε₁, hε₁, c₁⟩ := c₁
  obtain ⟨ε₂, hε₂, c₂⟩ := c₂
  obtain ⟨δ₁, hδ₁, f₁⟩ := f₁
  obtain ⟨δ₂, hδ₂, f₂⟩ := f₂
  -- near the seam the surface and the two framings are products
  have hK₁ : ∀ s y, -ε₁ < s → β (s, y) ∈ G₁.carrier → y ∈ K.carrier := fun s y hs hy => by
    rw [gc₁] at hy
    have h0 := (h.bicollar_mem_range_left_iff (s, y)).1 (image_subset_range _ _ hy)
    rw [show β (s, y) = j₁ (W₁.outCollar (halfLineMk (-s), y)) from
      BordismB.IsGluing.bicollar_of_nonpos h0 y, h.injective_left.mem_set_image] at hy
    exact ((c₁ _ ((halfLineCoord_mk_of_nonneg (neg_nonneg.2 h0)).trans_lt (neg_lt.1 hs))).1 y).1 hy
  have hK₂ : ∀ s y, s < ε₂ → β (s, y) ∈ G₂.carrier → y ∈ K.carrier := fun s y hs hy => by
    rw [gc₂] at hy
    have h0 := (h.bicollar_mem_range_right_iff (s, y)).1 (image_subset_range _ _ hy)
    rw [show β (s, y) = j₂ (W₂.inCollar (halfLineMk s, y)) from h.bicollar_of_nonneg h0 y,
      h.injective_right.mem_set_image] at hy
    exact ((c₂ _ ((halfLineCoord_mk_of_nonneg h0).trans_lt hs)).1 y).1 hy
  have hN₁ : ∀ s v, -δ₁ < s → s ≤ 0 → v ∈ K.framing → (seamFrame β s v).2 ∈ G₁.normal :=
    fun s v hs h0 hv => by
      have ht := halfLineCoord_mk_of_nonneg (neg_nonneg.2 h0)
      rw [gn₁, ← map_collarFrame (σ := -1) (by norm_num)
        (h.contMDiff_left.mdifferentiable (by simp))
        (W₁.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (n := ∞) (by simp)) hβ
        (BordismB.IsGluing.comp_outCollar_eq.trans (by simp only [neg_one_mul]; rfl))
        (by rw [ht, neg_one_mul, neg_neg]) v]
      exact mem_image_of_mem _ (f₁ _ (ht.trans_lt (neg_lt.1 hs)) v hv)
  have hN₂ : ∀ s v, s < δ₂ → 0 ≤ s → v ∈ K.framing → (seamFrame β s v).2 ∈ G₂.normal :=
    fun s v hs h0 hv => by
      have ht := halfLineCoord_mk_of_nonneg h0
      rw [gn₂, ← map_collarFrame (σ := 1) (by norm_num)
        (h.contMDiff_right.mdifferentiable (by simp))
        (W₂.isLocalDiffeomorph_inCollar.contMDiff.mdifferentiable (n := ∞) (by simp)) hβ
        (h.comp_inCollar_eq.trans (by simp only [one_mul]; rfl)) (by rw [ht, one_mul]) v]
      exact mem_image_of_mem _ (f₂ _ (ht.trans_lt hs) v hv)
  have hF : ∀ p ∈ G₁.normal, ∀ p' ∈ G₂.normal, p.proj = p'.proj → p = p' := by
    intro p hp p' hp' he
    obtain ⟨w₁, -, h₁⟩ := gc₁.le (G₁.proj_mem_carrier_of_mem_normal hp)
    obtain ⟨w₂, -, h₂⟩ := gc₂.le (G₂.proj_mem_carrier_of_mem_normal hp')
    obtain ⟨y, rfl, -⟩ := (h.eq_iff _ _).1 (h₁.trans (he.trans h₂.symm))
    have hy : β (0, y) = p.proj :=
      (BordismB.IsGluing.bicollar_of_nonpos le_rfl y).trans (by rw [neg_zero, h₁])
    obtain ⟨Ψ, -, hΨ⟩ := exists_framing_along K (q₀ := (0 : ℝ)) (I := 𝓘(ℝ, ℝ)) (y := fun _ => y)
      (.of_forall fun _ => ⟨contMDiffAt_const, hK₁ 0 y (neg_lt_zero.2 hε₁)
        (hy ▸ G₁.proj_mem_carrier_of_mem_normal hp)⟩)
    obtain ⟨hv, hvy⟩ := hΨ.self_of_nhds
    have hproj : (seamFrame β 0 (Ψ 0)).2.proj = p.proj :=
      (congrArg (fun y => β (0, y)) hvy).trans hy
    exact ((eq_and_exists_of_mem_normal (hN₁ 0 _ (neg_lt_zero.2 hδ₁) le_rfl hv)).1 p hp
      hproj.symm).trans ((eq_and_exists_of_mem_normal (hN₂ 0 _ hδ₂ le_rfl hv)).1 p' hp'
        (hproj.trans he).symm).symm
  refine exists_surface_of_forall_along ?_ ?_ ?_
  · rintro p (hp | hp) p' (hp' | hp') he
    · exact (eq_and_exists_of_mem_normal hp').1 p hp he
    · exact hF p hp p' hp' he
    · exact (hF p' hp' p hp he.symm).symm
    · exact (eq_and_exists_of_mem_normal hp').1 p hp he
  · rintro p (hp | hp)
    · obtain ⟨-, u, v, huv, hne⟩ := eq_and_exists_of_mem_normal hp
      exact ⟨u, v, hf.ge (Or.inl huv), hne⟩
    · obtain ⟨-, u, v, huv, hne⟩ := eq_and_exists_of_mem_normal hp
      exact ⟨u, v, hf.ge (Or.inr huv), hne⟩
  · intro S _ _ _ ι hι hmem s₀
    by_cases hs₂ : ι s₀ ∈ range j₂
    swap
    · obtain ⟨Ψ, hΨ, hΨN⟩ := exists_normal_along G₁ (q₀ := s₀) (y := ι) (by
        filter_upwards [hι.continuous.continuousAt.preimage_mem_nhds
          ((isCompact_range h.continuous_right).isClosed.isOpen_compl.mem_nhds hs₂)] with s hs
        exact ⟨hι s, (hc.le (hmem s)).resolve_right fun h' =>
          hs (image_subset_range _ _ (gc₂.le h'))⟩)
      exact ⟨Ψ, hΨ, hΨN.mono fun s hs => ⟨Or.inl hs.1, hs.2⟩⟩
    by_cases hs₁ : ι s₀ ∈ range j₁
    swap
    · obtain ⟨Ψ, hΨ, hΨN⟩ := exists_normal_along G₂ (q₀ := s₀) (y := ι) (by
        filter_upwards [hι.continuous.continuousAt.preimage_mem_nhds
          ((isCompact_range h.continuous_left).isClosed.isOpen_compl.mem_nhds hs₁)] with s hs
        exact ⟨hι s, (hc.le (hmem s)).resolve_left fun h' =>
          hs (image_subset_range _ _ (gc₁.le h'))⟩)
      exact ⟨Ψ, hΨ, hΨN.mono fun s hs => ⟨Or.inr hs.1, hs.2⟩⟩
    obtain ⟨w₁, hw₁⟩ := hs₁
    obtain ⟨w₂, hw₂⟩ := hs₂
    obtain ⟨y, rfl, -⟩ := (h.eq_iff _ _).1 (hw₁.trans hw₂.symm)
    have hy : β (0, y) = ι s₀ :=
      (BordismB.IsGluing.bicollar_of_nonpos le_rfl y).trans (by rw [neg_zero, hw₁])
    -- the coordinates of the bicollar
    obtain ⟨Φ, hΦ, hΦβ : EqOn β Φ Φ.source⟩ := h.isLocalDiffeomorph_bicollar (0, y)
    have hΦ₀ : Φ.symm (ι s₀) = (0, y) := by
      rw [← hy, hΦβ hΦ]
      exact Φ.left_inv hΦ
    have hsm : ∀ᶠ s in 𝓝 s₀, β (Φ.symm (ι s)) = ι s ∧
        ContMDiffAt (𝓡∂ 2) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (Φ.symm ∘ ι) s := by
      filter_upwards [hι.continuous.continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds
        (show ι s₀ ∈ Φ.target from hy ▸ hΦβ hΦ ▸ Φ.map_source hΦ))] with s hs
      exact ⟨(hΦβ (Φ.map_target hs)).trans (Φ.right_inv hs),
        (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hs)).comp s (hι s)⟩
    have hlt : ∀ᶠ s in 𝓝 s₀, (Φ.symm (ι s)).1 ∈ Ioo (-min ε₁ δ₁) (min ε₂ δ₂) :=
      (continuous_fst.continuousAt.comp hsm.self_of_nhds.2.continuousAt).preimage_mem_nhds
        (Ioo_mem_nhds (by rw [comp_apply, comp_apply, hΦ₀]; exact neg_lt_zero.2 (lt_min hε₁ hδ₁))
          (by rw [comp_apply, comp_apply, hΦ₀]; exact lt_min hε₂ hδ₂))
    obtain ⟨Ψ, hΨ, hΨK⟩ := exists_framing_along K (q₀ := s₀) (y := fun s => (Φ.symm (ι s)).2) (by
      filter_upwards [hsm, hlt] with s hs hs'
      refine ⟨contMDiffAt_snd.comp s hs.2, (hc.le (hmem s)).elim
        (fun h' => hK₁ _ _ ((neg_le_neg (min_le_left _ _)).trans_lt hs'.1) (hs.1.symm ▸ h'))
        fun h' => hK₂ _ _ (hs'.2.trans_le (min_le_left _ _)) (hs.1.symm ▸ h')⟩)
    refine ⟨_, contMDiffAt_tangentMap_prod h.contMDiff_bicollar
      (contMDiffAt_fst.comp s₀ hsm.self_of_nhds.2) hΨ, ?_⟩
    filter_upwards [hsm, hlt, hΨK] with s hs hs' hΨs
    refine ⟨(le_total (Φ.symm (ι s)).1 0).imp
      (fun h0 => hN₁ _ (Ψ s) ((neg_le_neg (min_le_right _ _)).trans_lt hs'.1) h0 hΨs.1)
      fun h0 => hN₂ _ (Ψ s) (hs'.2.trans_le (min_le_right _ _)) h0 hΨs.1, ?_⟩
    exact (congrArg (fun y => β ((Φ.symm (ι s)).1, y)) hΨs.2).trans hs.1

end FurtherTheorems.LinksInSpheres

end
