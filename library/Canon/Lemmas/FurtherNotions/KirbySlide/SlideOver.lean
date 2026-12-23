/-
A strip slides over a ring.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.Narrow
import Canon.Lemmas.FurtherNotions.KirbySlide.SlideRegion

/-!
# The slide of a strip over a ring

At a site of a slide the lower collar of the band of the strip slides over the ring and becomes the
upper collar of the pushed band.

## Main results

* `FurtherNotions.RelativeHandlebody.IsSlideSite.isLinkSlide`: the slide.
-/

open Set Function Filter Metric Topology Skein
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- A set that contains the conjugates of its points is equal to its conjugate. -/
theorem conj_image_eq {S : Set ℂ} (hS : ∀ z ∈ S, conj z ∈ S) : conj '' S = S := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact hS z hz
  · exact fun z hz => ⟨conj z, hS z hz, Complex.conj_conj z⟩

/-- Conjugation maps the open unit disc onto itself. -/
theorem conj_image_ball : conj '' ball (0 : ℂ) 1 = ball 0 1 :=
  conj_image_eq fun z hz => by simpa using hz

/-- Conjugation maps the closed disc of radius `2` onto itself. -/
theorem conj_image_closedBall : conj '' closedBall (0 : ℂ) 2 = closedBall 0 2 :=
  conj_image_eq fun z hz => by simpa using hz

/-- Conjugation maps the ring round the hole onto itself. -/
theorem conj_image_ring : conj '' ring 0 1 = ring 0 1 :=
  conj_image_eq fun z hz => ⟨by simpa using hz.1, by simpa using hz.2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : ℂ → M} {U : Set ℂ} {R L : Set M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} {i j : Fin n} {κ : ℝ}

namespace IsSlideSite

variable (h : IsSlideSite I e U R L b i j κ)

include h

omit h in
/-- The domain of the embedded region. -/
def region (e : ℂ → M) (U : Set ℂ) (g : ℝ × ℝ → M) (κ : ℝ) : Set ℂ :=
  {w | ‖w‖ ∈ Ioo (0 : ℝ) 8 ∧ ∀ z ∈ block, e z = annular g (profile κ) w → push weight z ∈ U}

omit h in
/-- The embedding of the region. -/
def regionMap (e : ℂ → M) (g : ℝ × ℝ → M) (κ : ℝ) (w : ℂ) : M :=
  move e (push weight) (annular g (profile κ) w)

/-- The domain of the embedded region is open. -/
theorem isOpen_region [T2Space M] : IsOpen (region e U (b i) κ) := by
  have hc : IsCompact (block ∩ push weight ⁻¹' Uᶜ) := isCompact_block.inter_right
    (h.isOpen.isClosed_compl.preimage (contDiff_push contDiff_weight).continuous)
  have hcl : IsClosed (e '' (block ∩ push weight ⁻¹' Uᶜ)) :=
    (hc.image_of_continuousOn (h.contMDiffOn.continuousOn.mono
      (inter_subset_left.trans (IsSite.block_subset_region.trans h.subset)))).isClosed
  have heq : region e U (b i) κ = {w | ‖w‖ ∈ Ioo (0 : ℝ) 8} ∩
      annular (b i) (profile κ) ⁻¹' (e '' (block ∩ push weight ⁻¹' Uᶜ))ᶜ := by
    ext w
    refine and_congr_right fun _ => ⟨?_, fun h1 z hz hzw => ?_⟩
    · rintro h1 ⟨z, ⟨hz, hzU⟩, hzw⟩
      exact hzU (h1 z hz hzw)
    · by_contra hcon
      exact h1 ⟨z, ⟨hz, hcon⟩, hzw⟩
  rw [heq]
  exact h.contMDiffOn_annular.continuousOn.isOpen_inter_preimage
    (isOpen_Ioo.preimage continuous_norm) hcl.isOpen_compl

/-- The map of the region is a smooth immersion. -/
theorem exists_regionMap_eq [IsManifold I ∞ M] [T2Space M] {w : ℂ}
    (hw : w ∈ region e U (b i) κ) : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ (regionMap e (b i) κ) w ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) I (regionMap e (b i) κ) w) := by
  have hann : IsOpen {w : ℂ | ‖w‖ ∈ Ioo (0 : ℝ) 8} := isOpen_Ioo.preimage continuous_norm
  obtain ⟨O, hO, G, hG, hOG, hGd⟩ := h.exists_local_move (contDiff_push contDiff_weight)
    (injective_fderiv_push contDiff_weight monotone_weight) (fun z hz => push_of_le_abs hz)
    hann hw.1 (s := {w : ℂ | ‖w‖ ∈ Ioo (0 : ℝ) 8}) hw.1 h.contMDiffOn_annular
    (h.injective_mfderiv_annular hw.1) (hann.uniqueDiffWithinAt hw.1)
    (fun v hv => h.band_subset i (h.annular_mem hv)) hw.2
  have hev : regionMap e (b i) κ =ᶠ[𝓝 w] G := by
    filter_upwards [hO, hann.mem_nhds hw.1] with v hv hv' using hOG v ⟨hv, hv'⟩
  exact ⟨(hG.contMDiffAt hO).congr_of_eventuallyEq hev, by rwa [hev.mfderiv_eq]⟩

/-- The strip and the ring are in different bands. -/
theorem notMem_ring {z : ℂ} (hz : e z ∈ band b i) : z ∉ ring 0 1 := fun hzr =>
  disjoint_left.1 (h.isBandFamily.pairwise_disjoint_band h.ne) hz
    (h.image_ring ▸ mem_image_of_mem e hzr)

/-- The map of the region is injective. -/
theorem injOn_regionMap : InjOn (regionMap e (b i) κ) (region e U (b i) κ) := by
  have hinj := h.injOn_move monotone_weight weight_nonneg weight_le_one
    (S := {x ∈ band b i | ∀ z ∈ block, e z = x → push weight z ∈ U})
    (fun x hx => h.band_subset i hx.1) (fun z hz hzS => hzS.2 z hz rfl)
    fun z _ hzS => h.notMem_ring hzS.1
  exact fun w hw v hv hwv => h.injOn_annular hw.1 hv.1
    (hinj ⟨h.annular_mem hw.1, hw.2⟩ ⟨h.annular_mem hv.1, hv.2⟩ hwv)

/-- The values of the map of the region are in the band of the strip, or in the disc and off the
other bands except for the ring. -/
theorem regionMap_notMem {k : Fin n} (hi : k ≠ i) (hj : k ≠ j) {w : ℂ}
    (hw : w ∈ region e U (b i) κ) : regionMap e (b i) κ w ∉ band b k := by
  intro hk
  by_cases hb : annular (b i) (profile κ) w ∈ e '' block
  · obtain ⟨z, hz, hzw⟩ := hb
    have h1 : regionMap e (b i) κ w = e (push weight z) := by
      rw [regionMap, ← hzw, move_apply h.injOn_block hz]
    rw [h1] at hk
    have h2 := push_mem_ball hz (weight_nonneg _) (weight_le_one _)
    rcases h.mem_of_apply_mem (hw.2 z hz hzw) h2 (h.band_subset k hk) with h3 | h3
    · exact disjoint_left.1 (h.isBandFamily.pairwise_disjoint_band hj) hk
        (h.image_ring ▸ mem_image_of_mem e h3)
    · exact disjoint_left.1 (h.isBandFamily.pairwise_disjoint_band hi) hk
        (h.image_lane (mem_image_of_mem e ⟨ball_subset_closedBall h2, h3⟩))
  · rw [regionMap, move_of_notMem hb] at hk
    exact disjoint_left.1 (h.isBandFamily.pairwise_disjoint_band hi) hk (h.annular_mem hw.1)

/-- On the inner ring of the region the band has not moved. -/
theorem regionMap_eq_of_le {w : ℂ} (hw : ‖w‖ ∈ Ioc (0 : ℝ) 2) :
    regionMap e (b i) κ w = annular (b i) (profile κ) w := by
  by_cases hb : annular (b i) (profile κ) w ∈ e '' block
  · obtain ⟨z, hz, hzw⟩ := hb
    have h1 : profile κ ‖w‖ ≤ -1 + 2 * κ := by
      rw [profile_of_le (by linarith [hw.2])]
      nlinarith [hw.2, h.pos]
    have h2 : z.im < -4 := by
      by_contra hcon
      have h3 := h.low z hz (not_lt.1 hcon)
      rw [hzw, h.bandHeight_annular ⟨hw.1, by linarith [hw.2]⟩] at h3
      linarith [h.pos]
    have h3 : push weight z = z := Complex.ext rfl (by
      show z.im + lift z.re * weight z.im = z.im
      rw [weight_of_le h2.le, mul_zero, add_zero])
    rw [regionMap, ← hzw, move_apply h.injOn_block hz, h3]
  · rw [regionMap, move_of_notMem hb]

/-- On the outer ring of the region the band is pushed with full weight. -/
theorem regionMap_eq_of_ge {w : ℂ} (hw : ‖w‖ ∈ Ico (6 : ℝ) 8) :
    regionMap e (b i) κ w = move e (push 1) (annular (b i) (profile κ) w) := by
  by_cases hb : annular (b i) (profile κ) w ∈ e '' block
  · obtain ⟨z, hz, hzw⟩ := hb
    have h1 : 1 - 2 * κ ≤ profile κ ‖w‖ := by
      rw [profile_of_ge (by linarith [hw.1])]
      nlinarith [hw.1, h.pos]
    have h2 : -15 / 4 < z.im := by
      by_contra hcon
      have h3 := h.high z hz (not_lt.1 hcon)
      rw [hzw, h.bandHeight_annular ⟨by linarith [hw.1], hw.2⟩] at h3
      linarith [h.pos]
    have h3 : push weight z = push 1 z := Complex.ext rfl (by
      show z.im + lift z.re * weight z.im = z.im + lift z.re * 1
      rw [weight_of_ge h2.le])
    rw [regionMap, ← hzw, move_apply h.injOn_block hz, move_apply h.injOn_block hz, h3]
  · rw [regionMap, move_of_notMem hb, move_of_notMem hb]

/-- The points that are pushed close to the ring have heights well inside the band. -/
theorem norm_mem_of_liftedTo {w : ℂ} (hw : w ∈ liftedTo e (b i) κ (closedBall 0 2)) :
    ‖w‖ ∈ Ioo (2 : ℝ) 6 := by
  obtain ⟨hw, z, hz, hzw, hz2⟩ := hw
  have h1 := h.bandHeight_annular hw
  rw [mem_closedBall_zero_iff] at hz2
  have hmono := strictMono_profile h.pos h.le
  constructor
  · rw [← hmono.lt_iff_lt, profile_of_le (r := 2) (by norm_num), ← h1, ← hzw]
    refine lt_of_lt_of_le ?_ (h.low z hz (not_lt.1 fun h2 => ?_))
    · linarith [h.pos]
    · have h3 : push weight z = z := Complex.ext rfl (by
        show z.im + lift z.re * weight z.im = z.im
        rw [weight_of_le h2.le, mul_zero, add_zero])
      rw [h3] at hz2
      linarith [seven_halves_le_norm hz.2]
  · rw [← hmono.lt_iff_lt, profile_of_ge (r := 6) (by norm_num), ← h1, ← hzw]
    refine lt_of_le_of_lt (h.high z hz (not_lt.1 fun h2 => ?_)) ?_
    · linarith [two_lt_norm_push hz (weight_of_ge h2.le)]
    · linarith [h.pos]

/-- The part of the region that is pushed to the ring is mapped onto the ring. -/
theorem image_liftedTo_ring [IsManifold I ∞ M] [T2Space M] :
    regionMap e (b i) κ '' liftedTo e (b i) κ (ring 0 1) = band b j := by
  rw [← h.image_ring]
  apply Subset.antisymm
  · rintro _ ⟨w, ⟨hw, z, hz, hzw, hzr⟩, rfl⟩
    exact ⟨_, hzr, by rw [regionMap, ← hzw, move_apply h.injOn_block hz]⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h1 := hz.1
    rw [mem_closedBall_zero_iff] at h1
    obtain ⟨v, hv1, hv2, hvz⟩ := exists_push_eq (z := z) (by
      rw [mem_ball_zero_iff]
      linarith)
    have hv : v ∈ block := ⟨hv1.le, hv2.le⟩
    obtain ⟨w, hw, hwv⟩ := h.exists_annular_eq hv hv2
    exact ⟨w, ⟨hw, v, hv, hwv.symm, hvz.symm ▸ hz⟩, by
      rw [regionMap, hwv, move_apply h.injOn_block hv, hvz]⟩

/-- **The slide over the ring.**  The lower collar of the band of the strip slides over the ring and
becomes the upper collar of the pushed band. -/
theorem isLinkSlide [IsManifold I ∞ M] [T2Space M] {L₁ L₂ : FramedLink I M}
    (h₁ : (L₁ : Set M) = (⋃ k ∈ ({i}ᶜ : Set (Fin n)), band b k) ∪
      b i '' (univ ×ˢ Icc (-1 + κ) (-1 + 2 * κ)))
    (h₂ : (L₂ : Set M) = (⋃ k ∈ ({i}ᶜ : Set (Fin n)), band b k) ∪
      move e (push 1) '' (b i '' (univ ×ˢ Icc (1 - 2 * κ) (1 - κ)))) : IsLinkSlide L₁ L₂ := by
  obtain ⟨γ, O, hγ, hO, hγS⟩ := h.exists_disc
  obtain ⟨C, hC⟩ := exists_sublink h.isBandFamily ({i, j}ᶜ)
  have hid : FloerAnalysis.BP.IsDisc (id : ℂ → ℂ) univ :=
    ⟨isOpen_univ, contMDiffOn_id, injOn_id _, fun z _ => by
      rw [mfderiv_id]
      exact lt_of_lt_of_eq one_pos (LinearMap.det_id (A := ℝ) (M := ℂ)).symm⟩
  have hring : ring 0 1 ⊆ closedBall (0 : ℂ) 2 := fun z hz => by
    have := hz.1
    norm_num at this ⊢
    exact this
  have h12 : ball (0 : ℂ) 1 ⊆ closedBall 0 2 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)
  have hγ2 := hγS _ subset_rfl conj_image_closedBall
  have hγ1 := hγS _ h12 conj_image_ball
  have hγr := hγS _ hring conj_image_ring
  have hCb : (⋃ k ∈ ({i}ᶜ : Set (Fin n)), band b k) = (C : Set M) ∪ band b j := by
    rw [hC]
    ext x
    simp only [mem_iUnion, mem_union, exists_prop]
    constructor
    · rintro ⟨k, hk, hx⟩
      by_cases hkj : k = j
      · exact Or.inr (hkj ▸ hx)
      · exact Or.inl ⟨k, fun h1 => h1.elim hk hkj, hx⟩
    · rintro (⟨k, hk, hx⟩ | hx)
      · exact ⟨k, fun h1 => hk (Or.inl h1), hx⟩
      · exact ⟨j, fun h1 => h.ne h1.symm, hx⟩
  have hsub : id '' closedBall (0 : ℂ) 7 \ (id '' ball 0 1 ∪ γ '' ball 0 1) ⊆
      region e U (b i) κ := by
    rintro _ ⟨⟨w, hw, rfl⟩, hw'⟩
    rw [mem_closedBall_zero_iff] at hw
    have h1 : 1 ≤ ‖w‖ := not_lt.1 fun h1 => hw' (Or.inl ⟨w, mem_ball_zero_iff.2 h1, rfl⟩)
    have hw8 : ‖w‖ ∈ Ioo (0 : ℝ) 8 := ⟨by linarith, by linarith⟩
    refine ⟨hw8, fun z hz hzw => by_contra fun hU => hw' (Or.inr ?_)⟩
    rw [hγ1]
    refine ⟨hw8, z, hz, hzw, by_contra fun h2 => hU (h.subset ⟨ball_subset_closedBall ?_, h2⟩)⟩
    exact push_mem_ball hz (weight_nonneg _) (weight_le_one _)
  have hnorm : ∀ r : ℝ, ring 0 r = {w | ‖w‖ ∈ Icc r (r + 1)} := fun r => by
    ext w
    simp only [ring, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt,
      mem_ofPred_eq, mem_Icc]
    exact and_comm
  have himage : ∀ r : ℝ, 0 < r → annular (b i) (profile κ) '' ring 0 r =
      b i '' (univ ×ˢ Icc (profile κ r) (profile κ (r + 1))) := fun r hr => by
    rw [hnorm, image_annular (h.isBandFamily.2.1 i) fun s hs => hr.trans_le hs.1,
      image_profile h.pos h.le (by linarith)]
  have hlower : regionMap e (b i) κ '' ring 0 1 = b i '' (univ ×ˢ Icc (-1 + κ) (-1 + 2 * κ)) := by
    rw [image_congr fun w hw => h.regionMap_eq_of_le ?_, himage 1 one_pos, profile_of_le
      (by norm_num), profile_of_le (by norm_num), mul_one, one_add_one_eq_two, mul_comm]
    rw [hnorm] at hw
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hupper : regionMap e (b i) κ '' ring 0 6 =
      move e (push 1) '' (b i '' (univ ×ˢ Icc (1 - 2 * κ) (1 - κ))) := by
    rw [image_congr fun w hw => h.regionMap_eq_of_ge ?_, ← image_image (move e (push 1)),
      himage 6 (by norm_num), profile_of_ge (by norm_num), profile_of_ge (by norm_num)]
    · rw [show 1 - κ * (8 - 6) = 1 - 2 * κ by ring, show 1 - κ * (8 - (6 + 1)) = 1 - κ by ring]
    · rw [hnorm] at hw
      exact ⟨hw.1, by linarith [hw.2]⟩
  refine isLinkSlide_of_discs hid hid hγ (subset_univ _) (subset_univ _) hO ?_ ?_ ?_ h.isOpen_region
    (fun w hw => (h.exists_regionMap_eq hw).1.contMDiffWithinAt) h.injOn_regionMap
    (fun w hw => (h.exists_regionMap_eq hw).2) hsub (C := C) ?_ ?_ ?_
  · exact image_mono (closedBall_subset_ball (by norm_num))
  · rw [hγ2, image_id]
    exact fun w hw => mem_ball_zero_iff.2 (h.norm_mem_of_liftedTo hw).2
  · rw [hγ2, image_id]
    refine disjoint_left.2 fun w hw hw' => ?_
    rw [mem_closedBall_zero_iff] at hw
    linarith [(h.norm_mem_of_liftedTo hw').1]
  · refine disjoint_left.2 ?_
    rintro _ hx ⟨w, hw, rfl⟩
    rw [hC] at hx
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨k, hk, hx⟩ := hx
    exact h.regionMap_notMem (fun h1 => hk (Or.inl h1)) (fun h1 => hk (Or.inr h1)) (hsub hw) hx
  · rw [h₁, hCb, image_id, Set.image_union, hγr, h.image_liftedTo_ring, hlower]
    ac_rfl
  · rw [h₂, hCb, image_id, Set.image_union, hγr, h.image_liftedTo_ring, hupper]
    ac_rfl

end IsSlideSite

end FurtherNotions.RelativeHandlebody

end
