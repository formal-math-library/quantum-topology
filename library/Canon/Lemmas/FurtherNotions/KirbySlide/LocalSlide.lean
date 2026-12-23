/-
A straight strip of a framed link is lifted over a ring by slides and isotopies.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.SlideOver

/-!
# Local slides

A disc with a hole is embedded in a manifold so that a framed link meets it in a ring round the hole
and in a straight strip that passes below the ring.  The link in which the strip passes above the
ring arises from it by slides and isotopies.  Nothing is assumed about the rest of the link, and no
parametrisation of its bands is needed.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_localSlide`: the local slide.
-/

open Set Function Filter Metric Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The bands of a framed link can be turned over. -/
theorem exists_flip {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {σ : ℝ}
    (hσ : |σ| = 1) : ∃ b' : Fin n → ℝ × ℝ → M, IsBandFamily I b' ∧ bandSet b' = bandSet b ∧
      ∀ k, band b' k = band b k ∧
        ∀ x ∈ band b k, bandHeight b' k x = σ * bandHeight b k x := by
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    simp at hσ
  have hσσ : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have habs : ∀ t, |0 + σ * t| = |t| := fun t => by rw [zero_add, abs_mul, hσ, one_mul]
  have hb' : IsBandFamily I fun k q => b k (widthAffine 0 σ q) := by
    refine ⟨fun k => (hb.1 k).comp (contDiff_widthAffine _ _).contMDiff, fun k s t => hb.2.1 k s _,
      fun k s t ht => injective_mfderiv_comp_widthAffine (hb.1 k) _ hσ0 _
        (hb.2.2.1 k s _ (by rwa [habs])), fun k l s t s' t' ht ht' h => ?_,
      fun k s t ht => hb.2.2.2.2 k s _ (by rwa [habs])⟩
    obtain ⟨h1, h2, h3⟩ := hb.2.2.2.1 k l s _ s' _ (by rwa [habs]) (by rwa [habs]) h
    exact ⟨h1, mul_left_cancel₀ hσ0 (add_left_cancel h2), h3⟩
  have hinv : ∀ k s t, b k (widthAffine 0 σ (s, σ * t)) = b k (s, t) := fun k s t => by
    rw [widthAffine_apply, zero_add, ← mul_assoc, hσσ, one_mul]
  have hband : ∀ k, band (fun k q => b k (widthAffine 0 σ q)) k = band b k := fun k => by
    apply Subset.antisymm
    · rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨_, ⟨mem_univ _, abs_le.1 ((habs t).trans_le (abs_le.2 ht))⟩, rfl⟩
    · rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨(s, σ * t), ⟨mem_univ _, abs_le.1 (by
        rw [abs_mul, hσ, one_mul]
        exact abs_le.2 ht)⟩, hinv k s t⟩
  refine ⟨_, hb', by simp only [bandSet_eq_iUnion, hband], fun k => ⟨hband k, ?_⟩⟩
  rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
  rw [hb.bandHeight_apply k (abs_le.2 ht), ← hinv k s t]
  exact hb'.bandHeight_apply k (p := (s, σ * t)) (by
    show |σ * t| ≤ 1
    rw [abs_mul, hσ, one_mul]
    exact abs_le.2 ht)

variable {e : ℂ → M} {U : Set ℂ} {R : Set M}

/-- A site is obtained by shrinking the domain of the embedding. -/
theorem exists_isSite [T2Space M] (hU : IsOpen U) (hAU : closedBall 0 7 \ ball 0 1 ⊆ U)
    (he : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ e U) (hi : InjOn e U)
    (hd : ∀ z ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) I e z)) (hR : IsClosed R)
    (hRe : Disjoint R (e '' (ball 0 7 \ ball 0 1))) {L : Set M}
    (hL : L = R ∪ e '' ((closedBall 0 7 \ ball 0 1) ∩ (ring 0 1 ∪ lane))) :
    ∃ U', IsSite I e U' R L := by
  have hopen : IsOpen (U ∩ e ⁻¹' Rᶜ ∪ U ∩ {z : ℂ | 1 < ‖z‖}) :=
    (he.continuousOn.isOpen_inter_preimage hU hR.isOpen_compl).union
      (hU.inter (isOpen_lt continuous_const continuous_norm))
  have hsub : U ∩ e ⁻¹' Rᶜ ∪ U ∩ {z : ℂ | 1 < ‖z‖} ⊆ U :=
    union_subset inter_subset_left inter_subset_left
  refine ⟨_, hopen, fun z hz => ?_, he.mono hsub, hi.mono hsub, fun z hz => hd z (hsub hz), hR, ?_,
    hL⟩
  · rcases lt_or_ge 1 ‖z‖ with h1 | h1
    · exact Or.inr ⟨hAU hz, h1⟩
    · exact Or.inl ⟨hAU hz, fun h2 => disjoint_left.1 hRe h2
        ⟨z, ⟨mem_ball_zero_iff.2 (by linarith), hz.2⟩, rfl⟩⟩
  · refine disjoint_left.2 ?_
    rintro _ hx ⟨z, ⟨hz | hz, hz7⟩, rfl⟩
    · exact hz.2 hx
    · exact disjoint_left.1 hRe hx ⟨z, ⟨hz7, fun h1 => by
        have h2 : 1 < ‖z‖ := hz.2
        rw [mem_ball_zero_iff] at h1
        linarith⟩, rfl⟩

/-- **The local slide.**  A disc with a hole is embedded in the manifold by `e`, and the framed link
meets it in a ring round the hole and in a straight strip below the ring.  Then the set in which the
strip is lifted over the ring is a framed link, which arises from the given one by isotopies and
slides. -/
theorem exists_localSlide [BoundarylessManifold I M] (hU : IsOpen U)
    (hAU : closedBall 0 7 \ ball 0 1 ⊆ U) (he : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ e U) (hi : InjOn e U)
    (hd : ∀ z ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) I e z)) (hR : IsClosed R)
    (hRe : Disjoint R (e '' (ball 0 7 \ ball 0 1))) {L : FramedLink I M}
    (hL : (L : Set M) = R ∪ e '' ((closedBall 0 7 \ ball 0 1) ∩
      (ring 0 1 ∪ {z | |z.im + 4| ≤ 1 / 2}))) :
    ∃ L' : FramedLink I M,
      Relation.EqvGen (fun K K' => K.IsotopicB K' ∨ IsLinkSlide K K') L L' ∧
      (L' : Set M) = R ∪ e '' ((closedBall 0 7 \ ball 0 1) ∩
        (ring 0 1 ∪ {z | |z.im + 4 - lift z.re| ≤ 1 / 2})) := by
  have := L.isManifold
  have := L.t2Space
  obtain ⟨V, h⟩ := exists_isSite hU hAU he hi hd hR hRe hL
  obtain ⟨n, b₀, hb₀, hLb₀⟩ := L.exists_bands
  obtain ⟨i, j, hij, hj, hi₀⟩ := h.exists_bands hb₀ hLb₀
  -- turn the band over so that the upper side of the strip lies on its upper edge
  obtain ⟨σ, hσ, hup₀⟩ := h.exists_edge hb₀ hi₀ hLb₀ (c := -7 / 2) (by norm_num [abs_of_pos])
  obtain ⟨b, hb, hLb, hbb⟩ := exists_flip hb₀ hσ
  rw [← (hbb j).1] at hj
  have hi' : e '' (closedBall 0 7 ∩ lane) ⊆ band b i := hi₀.trans (hbb i).1.symm.subset
  have hLb' : (L : Set M) = bandSet b := hLb₀.trans hLb.symm
  have hmem : ∀ z ∈ block, e z ∈ band b₀ i := fun z hz =>
    hi₀ (mem_image_of_mem e ⟨ball_subset_closedBall (block_subset hz), hz.2⟩)
  have hup : ∀ z ∈ block, z.im = -7 / 2 → bandHeight b i (e z) = 1 := fun z hz hzi => by
    rw [(hbb i).2 _ (hmem z hz), hup₀ z hz hzi, ← abs_mul_abs_self, hσ, one_mul]
  have hinner : ∀ z ∈ block, |z.im + 4| < 1 / 2 → |bandHeight b i (e z)| < 1 := fun z hz hz' =>
    h.abs_bandHeight_lt hb hi' (block_subset hz) hz'
  have hside : ∀ z ∈ block, z.im = -7 / 2 ∨ z.im = -9 / 2 ∨ |z.im + 4| < 1 / 2 := fun z hz => by
    rcases hz.2.out.lt_or_eq with h1 | h1
    · exact Or.inr (Or.inr h1)
    · rcases (abs_eq (by norm_num)).1 h1 with h2 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
  -- the pushed link and its bands
  obtain ⟨b', hb', hbb', hLp⟩ := h.exists_pushed_bands hb hLb'
  have hoff : ∀ k ≠ i, ∀ x ∈ band b k, move e (push 1) x = x := fun k hk x hx =>
    move_of_notMem fun h1 => by
      obtain ⟨z, hz, rfl⟩ := h1
      exact disjoint_left.1 (hb.pairwise_disjoint_band hk) hx ((hbb i).1 ▸ hmem z hz)
  have himage : ∀ k, ∀ T ⊆ Icc (-1 : ℝ) 1,
      b' k '' (univ ×ˢ T) = move e (push 1) '' (b k '' (univ ×ˢ T)) := fun k T hT => by
    rw [image_image]
    exact image_congr fun q hq => hbb' k q.1 q.2 (abs_le.2 (hT hq.2))
  have hother : (⋃ k ∈ ({i}ᶜ : Set (Fin n)), band b' k) = ⋃ k ∈ ({i}ᶜ : Set (Fin n)), band b k :=
    iUnion₂_congr fun k hk => by
      rw [band, himage k _ subset_rfl]
      exact (image_congr (hoff k hk)).trans (image_id' _)
  set L' : FramedLink I M := ⟨_, n, b', hb', hLp.symm⟩
  refine ⟨L', ?_, rfl⟩
  obtain ⟨τ, hτ, hlow⟩ := h.exists_edge hb hi' hLb' (c := -9 / 2) (by norm_num [abs_of_pos])
  rcases (abs_eq zero_le_one).1 hτ with rfl | rfl
  · -- both sides of the strip lie on one edge: the other collar does not move
    obtain ⟨κ, hκ, hκb⟩ := h.exists_distance hb hi' isCompact_block subset_rfl (σ := -1)
      fun z hz => by
        rcases hside z hz with h1 | h1 | h1
        · rw [hup z hz h1]
          norm_num
        · rw [hlow z hz h1]
          norm_num
        · linarith [(abs_lt.1 (hinner z hz h1)).1]
    have hc0 : 0 < min κ 1 := lt_min hκ one_pos
    have hc1 := min_le_right κ 1
    obtain ⟨L₁, h₁, hL₁⟩ := exists_isotopicB_narrow hb i (a := -1) (c := -1 + min κ 1 / 2) le_rfl
      (by linarith) (by linarith) hLb'
    obtain ⟨L₂, h₂, hL₂⟩ := exists_isotopicB_narrow hb' i (a := -1) (c := -1 + min κ 1 / 2) le_rfl
      (by linarith) (by linarith) (L := L') hLp.symm
    have h12 : L₁ = L₂ := by
      refine FramedLink.ext ?_
      rw [hL₁, hL₂, hother, himage i _ (Icc_subset_Icc le_rfl (by linarith))]
      congr 1
      refine ((image_congr ?_).trans (image_id' _)).symm
      rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      refine move_of_notMem ?_
      rintro ⟨z, hz, hzt⟩
      have h3 := hκb z hz
      rw [hzt, hb.bandHeight_apply i (abs_le.2 ⟨ht.1, by linarith [ht.2]⟩)] at h3
      linarith [ht.2, min_le_left κ 1]
    exact .rel _ _ (Or.inl (h₁.trans _ _ _ (h12 ▸ h₂.symm)))
  · -- the strip runs along the band
    obtain ⟨κ₁, hκ₁, hκ₁b⟩ := h.exists_distance hb hi' (isCompact_block.inter_right
      (isClosed_le continuous_const Complex.continuous_im)) (K := block ∩ {z | -4 ≤ z.im})
      inter_subset_left (σ := -1) fun z hz => by
        rcases hside z hz.1 with h1 | h1 | h1
        · rw [hup z hz.1 h1]
          norm_num
        · linarith [hz.2.out]
        · linarith [(abs_lt.1 (hinner z hz.1 h1)).1]
    obtain ⟨κ₂, hκ₂, hκ₂b⟩ := h.exists_distance hb hi' (isCompact_block.inter_right
      (isClosed_le Complex.continuous_im continuous_const)) (K := block ∩ {z | z.im ≤ -15 / 4})
      inter_subset_left (σ := 1) fun z hz => by
        rcases hside z hz.1 with h1 | h1 | h1
        · linarith [hz.2.out]
        · rw [hlow z hz.1 h1]
          norm_num
        · linarith [(abs_lt.1 (hinner z hz.1 h1)).2]
    set κ := min (1 / 8) (min κ₁ κ₂ / 3) with hκ
    have hκ0 : 0 < κ := lt_min (by norm_num) (div_pos (lt_min hκ₁ hκ₂) (by norm_num))
    have hκ8 : κ ≤ 1 / 8 := min_le_left _ _
    have hκ3 : 3 * κ ≤ min κ₁ κ₂ := by linarith [min_le_right (1 / 8) (min κ₁ κ₂ / 3)]
    have hS : IsSlideSite I e V R L b i j κ := ⟨h, hb, hLb', hij, hj, hi', hκ0, hκ8,
      fun z hz hz' => by linarith [hκ₁b z ⟨hz, hz'⟩, min_le_left κ₁ κ₂],
      fun z hz hz' => by linarith [hκ₂b z ⟨hz, hz'⟩, min_le_right κ₁ κ₂]⟩
    obtain ⟨L₁, h₁, hL₁⟩ := exists_isotopicB_narrow hb i (a := -1 + κ) (c := -1 + 2 * κ)
      (by linarith) (by linarith) (by linarith) hLb'
    obtain ⟨L₂, h₂, hL₂⟩ := exists_isotopicB_narrow hb' i (a := 1 - 2 * κ) (c := 1 - κ)
      (by linarith) (by linarith) (by linarith) (L := L') hLp.symm
    rw [hother, himage i _ (Icc_subset_Icc (by linarith) (by linarith))] at hL₂
    exact .trans _ _ _ (.rel _ _ (Or.inl h₁)) (.trans _ _ _
      (.rel _ _ (Or.inr (hS.isLinkSlide hL₁ hL₂))) (.symm _ _ (.rel _ _ (Or.inl h₂))))

end FurtherNotions.RelativeHandlebody

end
