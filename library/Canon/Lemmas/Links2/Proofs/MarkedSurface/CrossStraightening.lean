/-
Any two arc systems of the square are exchanged by a homeomorphism that keeps the cross.
-/
import Canon.Lemmas.MarkedSurface.ResolutionChartChange

/-!
# Straightening an arc system along the cross

The homeomorphism of the square that carries one arc system to another can be chosen to map the
cross onto itself.  Hence two pairs of resolutions of a subset `K` at the same crossing are carried
to each other, possibly with their members exchanged, by one isotopy that fixes the marked points
and whose last homeomorphism maps `K` onto itself.

## Main results

* `Published2.Links.MarkedSurface.exists_homeomorph_cross`: the homeomorphism of the square.
* `Published2.Links.MarkedSurface.isPairIsotopic_or`: the isotopy between two pairs of resolutions.
-/

open Set Topology Complex MarkedSurface

open private exists_homeomorph_of_glue exists_homeomorph_mul_sector exists_ray_of_mem_inter
  radialProfile_mem_Icc image_radialProfile_Icc from Canon.Lemmas.MarkedSurface.SquareStraightening

namespace Published2.Links.MarkedSurface

/-- For two arc systems of the square `|re z| + |im z| ≤ 1` there is a homeomorphism of the square
which fixes the boundary pointwise, stretches the half-axes and maps the arcs of the first system
onto those of the second. -/
theorem exists_homeomorph_cross {t t' : Fin 4 → ℝ} {β β' : Fin 4 → Set ℂ}
    (h : IsArcSystem t β) (h' : IsArcSystem t' β') :
    ∃ H : ℂ → ℂ, ContinuousOn H (diamond 1) ∧ InjOn H (diamond 1) ∧
      H '' diamond 1 = diamond 1 ∧ (∀ z : ℂ, |z.re| + |z.im| = 1 → H z = z) ∧
      (∀ j : Fin 4, ∀ r ∈ Icc (0 : ℝ) 1, H (r * I ^ (j : ℕ)) =
        (Jordan.radialProfile (t j) (t' j) 1 r : ℝ) * I ^ (j : ℕ)) ∧
      ∀ j : Fin 4, H '' β j = β' j := by
  have hu : ∀ j : Fin 4, I ^ (j : ℕ) ≠ 0 := fun j => pow_ne_zero _ I_ne_zero
  -- the homeomorphisms of the four quadrants
  have hq : ∀ j : Fin 4, ∃ G : ℂ → ℂ,
      ContinuousOn G ((fun z => I ^ (j : ℕ) * z) '' sector) ∧
      InjOn G ((fun z => I ^ (j : ℕ) * z) '' sector) ∧
      G '' ((fun z => I ^ (j : ℕ) * z) '' sector) = (fun z => I ^ (j : ℕ) * z) '' sector ∧
      (∀ w ∈ sector, w.re + w.im = 1 → G (I ^ (j : ℕ) * w) = I ^ (j : ℕ) * w) ∧
      (∀ r ∈ Icc (0 : ℝ) 1,
        G (r * I ^ (j : ℕ)) = (Jordan.radialProfile (t j) (t' j) 1 r : ℝ) * I ^ (j : ℕ)) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, G (r * (I ^ (j : ℕ) * I)) =
        (Jordan.radialProfile (t (j + 1)) (t' (j + 1)) 1 r : ℝ) * (I ^ (j : ℕ) * I)) ∧
      G '' β j = β' j := fun j => by
    have hβ := h.isArc j
    have hβs := h.subset j
    have hβ' := h'.isArc j
    have hβs' := h'.subset j
    rw [I_pow_fin_add_one] at hβ hβs hβ' hβs'
    exact exists_homeomorph_mul_sector (hu j) (h.pos j) (h.lt_one j) (h.pos (j + 1))
      (h.lt_one (j + 1)) (h'.pos j) (h'.lt_one j) (h'.pos (j + 1)) (h'.lt_one (j + 1))
      hβ hβs hβ' hβs'
  choose G hGc hGinj hGimg hGfix hG0 hG1 hGβ using hq
  -- the points of the half-axes of a quadrant, and the origin, lie in the quadrant
  have hraymem : ∀ j k : Fin 4, ∀ r ∈ Icc (0 : ℝ) 1, (k = j ∨ k = j + 1 ∨ r = 0) →
      (r : ℂ) * I ^ (k : ℕ) ∈ (fun z => I ^ (j : ℕ) * z) '' sector := by
    rintro j k r hr (rfl | rfl | rfl)
    · exact ⟨r, ⟨by simpa using hr.1, by simp, by simpa using hr.2⟩, mul_comm _ _⟩
    · refine ⟨r * I, ⟨by simp, by simpa using hr.1, by simpa using hr.2⟩, ?_⟩
      rw [I_pow_fin_add_one]
      ring
    · exact ⟨0, ⟨by simp, by simp, by simp⟩, by simp⟩
  -- there the homeomorphism of the quadrant is given by the radial profile
  have hray : ∀ j k : Fin 4, ∀ r ∈ Icc (0 : ℝ) 1, (k = j ∨ k = j + 1 ∨ r = 0) →
      G j ((r : ℂ) * I ^ (k : ℕ)) =
        (Jordan.radialProfile (t k) (t' k) 1 r : ℝ) * I ^ (k : ℕ) := by
    rintro j k r hr (rfl | rfl | rfl)
    · exact hG0 k r hr
    · rw [I_pow_fin_add_one]
      exact hG1 j r hr
    · have h00 := hG0 j 0 (left_mem_Icc.2 zero_le_one)
      rw [radialProfile_zero (h.pos j)] at h00
      simp only [ofReal_zero, zero_mul] at h00
      rw [radialProfile_zero (h.pos k)]
      simpa only [ofReal_zero, zero_mul] using h00
  have hcompat : ∀ i j : Fin 4, ∀ z ∈ (fun z => I ^ (i : ℕ) * z) '' sector,
      z ∈ (fun z => I ^ (j : ℕ) * z) '' sector → G i z = G j z := by
    intro i j z hzi hzj
    rcases eq_or_ne i j with rfl | hij
    · rfl
    obtain ⟨k, r, hr, rfl, hki, hkj⟩ := exists_ray_of_mem_inter hij hzi hzj
    rw [hray i k r hr hki, hray j k r hr hkj]
  have hpull : ∀ i j : Fin 4, ∀ z ∈ (fun z => I ^ (j : ℕ) * z) '' sector,
      G j z ∈ (fun z => I ^ (i : ℕ) * z) '' sector →
        z ∈ (fun z => I ^ (i : ℕ) * z) '' sector := by
    intro i j z hzj hGz
    rcases eq_or_ne i j with rfl | hij
    · exact hzj
    have hGzj : G j z ∈ (fun z => I ^ (j : ℕ) * z) '' sector :=
      hGimg j ▸ mem_image_of_mem _ hzj
    obtain ⟨k, r, hr, hzr, hki, hkj⟩ := exists_ray_of_mem_inter hij hGz hGzj
    have hr' : Jordan.radialProfile (t' k) (t k) 1 r ∈ Icc (0 : ℝ) 1 :=
      radialProfile_mem_Icc (h'.pos k) (h'.lt_one k) (h.pos k) (h.lt_one k) hr
    have hr0 : r = 0 → Jordan.radialProfile (t' k) (t k) 1 r = 0 := fun h0 => by
      rw [h0, radialProfile_zero (h'.pos k)]
    have hki' := hki.imp_right (Or.imp_right hr0)
    have hkj' := hkj.imp_right (Or.imp_right hr0)
    have hz : z = (Jordan.radialProfile (t' k) (t k) 1 r : ℝ) * I ^ (k : ℕ) := by
      refine hGinj j hzj (hraymem j k _ hr' hkj') ?_
      rw [hray j k _ hr' hkj',
        Jordan.radialProfile_radialProfile (h'.pos k) (h'.lt_one k) (h.pos k) (h.lt_one k), hzr]
    rw [hz]
    exact hraymem i k _ hr' hki'
  obtain ⟨H, hHc, hHinj, hHimg, hH⟩ := exists_homeomorph_of_glue
    (T := fun j : Fin 4 => (fun z => I ^ (j : ℕ) * z) '' sector)
    (fun j => (Homeomorph.mulLeft₀ _ (hu j)).isClosed_image.2 isClosed_sector) hGc hGinj
    hGimg hcompat hpull
  -- the four quadrants cover the square
  have hcover : (⋃ j : Fin 4, (fun z => I ^ (j : ℕ) * z) '' sector) = diamond 1 := by
    refine Subset.antisymm (iUnion_subset ?_) fun z hz => ?_
    · rintro j _ ⟨w, hw, rfl⟩
      show |(I ^ (j : ℕ) * w).re| + |(I ^ (j : ℕ) * w).im| ≤ 1
      rw [abs_re_add_abs_im_I_pow_mul, abs_of_nonneg hw.1, abs_of_nonneg hw.2.1]
      exact hw.2.2
    · have hz1 : |z.re| + |z.im| ≤ 1 := hz
      rcases le_total 0 z.re with hre | hre <;> rcases le_total 0 z.im with him | him
      · rw [abs_of_nonneg hre, abs_of_nonneg him] at hz1
        exact mem_iUnion.2 ⟨0, z, ⟨hre, him, hz1⟩, by simp⟩
      · rw [abs_of_nonneg hre, abs_of_nonpos him] at hz1
        refine mem_iUnion.2 ⟨3, I * z, ⟨by simpa using him, by simpa using hre, ?_⟩, ?_⟩
        · rw [I_mul_re, I_mul_im]
          linarith
        · simp [pow_succ, ← mul_assoc]
      · rw [abs_of_nonpos hre, abs_of_nonneg him] at hz1
        refine mem_iUnion.2 ⟨1, -(I * z), ⟨by simpa using him, by simpa using hre, ?_⟩, ?_⟩
        · rw [neg_re, neg_im, I_mul_re, I_mul_im]
          linarith
        · simp [← mul_assoc]
      · rw [abs_of_nonpos hre, abs_of_nonpos him] at hz1
        refine mem_iUnion.2 ⟨2, -z, ⟨by simpa using hre, by simpa using him, ?_⟩, ?_⟩
        · rw [neg_re, neg_im]
          linarith
        · simp
  rw [hcover] at hHc hHinj hHimg
  refine ⟨H, hHc, hHinj, hHimg, fun z hz => ?_, fun j r hr => ?_, fun j => ?_⟩
  · have hzd : z ∈ ⋃ j : Fin 4, (fun z => I ^ (j : ℕ) * z) '' sector := by
      rw [hcover]
      exact hz.le
    obtain ⟨j, hj⟩ := mem_iUnion.1 hzd
    rw [hH j hj]
    obtain ⟨w, hw, rfl⟩ := hj
    refine hGfix j w hw ?_
    rw [abs_re_add_abs_im_I_pow_mul, abs_of_nonneg hw.1, abs_of_nonneg hw.2.1] at hz
    exact hz
  · rw [hH j (hraymem j j r hr (Or.inl rfl)), hray j j r hr (Or.inl rfl)]
  · have hsub : β j ⊆ (fun z => I ^ (j : ℕ) * z) '' sector := by
      intro z hz
      rcases h.subset j hz with ⟨w, hw, rfl⟩ | rfl | rfl
      · exact ⟨w, ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩, rfl⟩
      · exact hraymem j j (t j) ⟨(h.pos j).le, (h.lt_one j).le⟩ (Or.inl rfl)
      · exact hraymem j (j + 1) (t (j + 1)) ⟨(h.pos _).le, (h.lt_one _).le⟩
          (Or.inr (Or.inl rfl))
    rw [((hH j).mono hsub).image_eq, hGβ j]

/-- A homeomorphism of the square as in `exists_homeomorph_cross` maps the pictures of the first arc
system onto those of the second, and the cross onto itself. -/
theorem image_picture {t t' : Fin 4 → ℝ} {β β' : Fin 4 → Set ℂ} (h : IsArcSystem t β)
    (h' : IsArcSystem t' β') {H : ℂ → ℂ} (hH : ∀ j : Fin 4, ∀ r ∈ Icc (0 : ℝ) 1,
      H (r * I ^ (j : ℕ)) = (Jordan.radialProfile (t j) (t' j) 1 r : ℝ) * I ^ (j : ℕ))
    (hβ : ∀ j : Fin 4, H '' β j = β' j) :
    (∀ s, H '' picture t β s = picture t' β' s) ∧ H '' (cross ∩ diamond 1) = cross ∩ diamond 1 := by
  have hseg : ∀ (j : Fin 4) {A B : Set ℝ}, A ⊆ Icc 0 1 →
      Jordan.radialProfile (t j) (t' j) 1 '' A = B →
      H '' ((fun r : ℝ => (r : ℂ) * I ^ (j : ℕ)) '' A) =
        (fun r : ℝ => (r : ℂ) * I ^ (j : ℕ)) '' B := by
    rintro j A _ hA rfl
    rw [image_image, image_image]
    exact image_congr fun r hr => hH j r (hA hr)
  refine ⟨fun s => ?_, ?_⟩
  · simp only [picture, image_union, image_iUnion, hβ]
    congr 2
    refine iUnion_congr fun j => ?_
    rw [segment_ofReal_mul_self (h.lt_one j).le, segment_ofReal_mul_self (h'.lt_one j).le]
    exact hseg j (Icc_subset_Icc_left (h.pos j).le)
      (image_radialProfile_Icc (h.pos j) (h.lt_one j) (h'.pos j) (h'.lt_one j))
  · rw [cross_inter_diamond zero_le_one, image_iUnion]
    refine iUnion_congr fun j => ?_
    rw [segment_zero_ofReal_mul zero_le_one]
    refine hseg j subset_rfl (Subset.antisymm ?_ fun r hr => ?_)
    · rintro _ ⟨r, hr, rfl⟩
      exact radialProfile_mem_Icc (h.pos j) (h.lt_one j) (h'.pos j) (h'.lt_one j) hr
    · exact ⟨_, radialProfile_mem_Icc (h'.pos j) (h'.lt_one j) (h.pos j) (h.lt_one j) hr,
        Jordan.radialProfile_radialProfile (h'.pos j) (h'.lt_one j) (h.pos j) (h.lt_one j) r⟩

variable {S : Type*} [TopologicalSpace S]

/-- The subsets `K₁`, `K₂` are carried onto `K₁'`, `K₂'` by an isotopy of the marked surface
`(S, M)` whose last homeomorphism keeps the subset `K` and its point `p`. -/
def IsPairIsotopic (M K : Set S) (p : S) (K₁ K₂ K₁' K₂' : Set S) : Prop :=
  ∃ h : unitInterval → S ≃ₜ S, Continuous (fun x : unitInterval × S => h x.1 x.2) ∧
    h 0 = Homeomorph.refl S ∧ (∀ t, ∀ x ∈ M, h t x = x) ∧ h 1 p = p ∧ h 1 '' K = K ∧
    h 1 '' K₁ = K₁' ∧ h 1 '' K₂ = K₂'

variable {M K K₁ K₂ K₁' K₂' K₁'' K₂'' : Set S} {p : S}

/-- Such isotopies can be performed one after the other. -/
theorem IsPairIsotopic.trans (H : IsPairIsotopic M K p K₁ K₂ K₁' K₂')
    (H' : IsPairIsotopic M K p K₁' K₂' K₁'' K₂'') : IsPairIsotopic M K p K₁ K₂ K₁'' K₂'' := by
  obtain ⟨h, hc, h0, hM, hp, hK, h1, h2⟩ := H
  obtain ⟨h', hc', h0', hM', hp', hK', h1', h2'⟩ := H'
  have himg : ∀ A : Set S, (h 1).trans (h' 1) '' A = h' 1 '' (h 1 '' A) := fun A =>
    image_comp (h' 1) (h 1) A
  refine ⟨fun t => (h t).trans (h' t), hc'.comp (continuous_fst.prodMk hc), ?_, fun t x hx => ?_,
    ?_, ?_, ?_, ?_⟩
  · ext x
    simp [h0, h0']
  · rw [Homeomorph.trans_apply, hM t x hx, hM' t x hx]
  · rw [Homeomorph.trans_apply, hp, hp']
  · rw [himg, hK, hK']
  · rw [himg, h1, h1']
  · rw [himg, h2, h2']

/-- Pictures of two arc systems, implanted in place of a crossing through the same chart, are
carried to each other by one isotopy which keeps the crossing. -/
theorem isPairIsotopic_implantPicture [T2Space S] (f : OpenPartialHomeomorph S ℂ)
    (hp : p ∈ f.source) (hp0 : f p = 0) (hD : diamond 1 ⊆ f.target)
    (hM : ∀ x ∈ f.source ∩ M, 1 < |(f x).re| + |(f x).im|)
    (hK : f '' (K ∩ f.source) = cross ∩ f.target) {t t' : Fin 4 → ℝ} {β β' : Fin 4 → Set ℂ}
    (h : IsArcSystem t β) (h' : IsArcSystem t' β') (s s' : Fin 4) :
    IsPairIsotopic M K p (implantPicture f K (picture t β s)) (implantPicture f K (picture t β s'))
      (implantPicture f K (picture t' β' s)) (implantPicture f K (picture t' β' s')) := by
  obtain ⟨H, hHc, hHinj, hHimg, hHfix, hHr, hHβ⟩ := exists_homeomorph_cross h h'
  obtain ⟨hHP, hHX⟩ := image_picture h h' hHr hHβ
  obtain ⟨G, G', hG, hG', hl, hr, hsupp, h0, h1⟩ :=
    exists_isotopy_diamond hHc hHinj hHimg hHfix
  obtain ⟨g, hgc, hg0, hgoff, hgon⟩ :=
    exists_isotopy_of_chart f isCompact_square hD G G' hG hG' hl hr hsupp h0
  have hDs : ∀ {z}, z ∈ diamond 1 → f.symm z ∈ f.source := fun hz => f.map_target (hD hz)
  have hgD : ∀ {P Q : Set ℂ}, P ⊆ diamond 1 → H '' P = Q → g 1 '' (f.symm '' P) = f.symm '' Q := by
    rintro P _ hP rfl
    rw [image_image, image_image]
    refine image_congr fun z hz => ?_
    rw [hgon 1 _ (hDs (hP hz)), f.right_inv (hD (hP hz)), h1 z (hP hz)]
  have hout : g 1 '' (K \ f.symm '' diamond 1) = K \ f.symm '' diamond 1 :=
    (image_congr fun x hx => hgoff 1 x hx.2).trans (image_id' _)
  have hgP : ∀ s, g 1 '' implantPicture f K (picture t β s) =
      implantPicture f K (picture t' β' s) := fun s => by
    rw [implantPicture, image_union, hout, hgD (h.picture_subset_diamond s) (hHP s), implantPicture]
  have hKX : K = (K \ f.symm '' diamond 1) ∪ f.symm '' (cross ∩ diamond 1) := by
    ext x
    by_cases hx : x ∈ f.symm '' diamond 1
    · obtain ⟨z, hz, rfl⟩ := hx
      have hz' : f.symm z ∈ K ↔ z ∈ cross := by
        rw [(image_inter_source_eq_iff f).1 hK _ (hDs hz), f.right_inv (hD hz)]
      refine ⟨fun h => .inr ⟨z, ⟨hz'.1 h, hz⟩, rfl⟩, ?_⟩
      rintro (h | ⟨w, hw, e⟩)
      · exact h.1
      · rw [f.symm.injOn (hD hw.2) (hD hz) e] at hw
        exact hz'.2 hw.1
    · exact ⟨fun h => .inl ⟨h, hx⟩, fun h => h.elim (fun h => h.1)
        fun ⟨z, hz, e⟩ => (hx ⟨z, hz.2, e⟩).elim⟩
  have h00 : (0 : ℂ) ∈ diamond 1 := by simp [diamond]
  refine ⟨g, hgc, hg0, fun t x hx => hgoff t x ?_, ?_, ?_, hgP s, hgP s'⟩
  · rintro ⟨z, hz, rfl⟩
    refine (hM _ ⟨hDs hz, hx⟩).not_ge ?_
    rw [f.right_inv (hD hz)]
    exact hz
  · have hH0 := hHr 0 0 (left_mem_Icc.2 zero_le_one)
    rw [radialProfile_zero (h.pos 0), ofReal_zero, zero_mul] at hH0
    rw [hgon 1 p hp, hp0, h1 0 h00, hH0, ← hp0, f.left_inv hp]
  · nth_rewrite 1 [hKX]
    rw [image_union, hout, hgD inter_subset_right hHX, ← hKX]

/-- **The resolutions of a crossing do not depend on the chart.**  On a Hausdorff space with a
closed set of marked points, one isotopy that keeps the subset `K` and its crossing `p` carries any
pair of resolutions there to any other pair, possibly after exchanging the members of one pair. -/
theorem isPairIsotopic_or [T2Space S] (hM : IsClosed M) (h : IsResolution M K p K₁ K₂)
    (h' : IsResolution M K p K₁' K₂') :
    IsPairIsotopic M K p K₁ K₂ K₁' K₂' ∨ IsPairIsotopic M K p K₁ K₂ K₂' K₁' := by
  obtain ⟨f, c, hc, hc1, hp, hp0, hD, hfM, hK, rfl, rfl⟩ := h.exists_chart hM
  obtain ⟨f', c', hc', hc1', hp', hp0', hD', hfM', hK', rfl, rfl⟩ := h'.exists_chart hM
  obtain ⟨ρ, t, β, s, hρ, hρ1, hβ, e0, e1⟩ :=
    exists_implantPicture_eq f f' hp hp0 hD hK hp' hp0' hD' hK'
  have h1 := isPairIsotopic_implantPicture f hp hp0 hD hfM hK (isArcSystem_stdArc hc hc1)
    (isArcSystem_stdArc hρ hρ1) 0 1
  rw [e0, e1] at h1
  have h2 := h1.trans (isPairIsotopic_implantPicture f' hp' hp0' hD' hfM' hK' hβ
    (isArcSystem_stdArc hc' hc1') s (s + 1))
  have h3 : picture (fun _ => c') (stdArc c') 2 = picture (fun _ => c') (stdArc c') 0 :=
    picture_add_two _ _ 0
  have h4 : picture (fun _ => c') (stdArc c') 3 = picture (fun _ => c') (stdArc c') 1 :=
    picture_add_two _ _ 1
  obtain rfl | rfl | rfl | rfl := (by decide : ∀ s : Fin 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) s
  · exact .inl h2
  · rw [show (1 : Fin 4) + 1 = 2 from rfl, h3] at h2
    exact .inr h2
  · rw [show (2 : Fin 4) + 1 = 3 from rfl, h3, h4] at h2
    exact .inl h2
  · rw [show (3 : Fin 4) + 1 = 0 from rfl, h4] at h2
    exact .inr h2

end Published2.Links.MarkedSurface
