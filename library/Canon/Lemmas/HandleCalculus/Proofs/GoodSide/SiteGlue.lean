/-
Functions on a manifold with a slide site.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.SiteSaddle
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.TubeDomain

/-!
# Functions on a three-manifold with a slide site

A slide site of two families of tubes of a three-manifold is the picture of a slide of nodes read
in the level. Functions given in the site and on the tubes, which agree at the ends of the tube
which is slid, glue to a function on the manifold.

## Main definitions and results

* `HandleCalculus.Site.IsSlideSite T T' i j Φ`; `siteBox`, `siteCore`;
* `HandleCalculus.Site.IsSlideSite.exists_glue`: gluing;
* `IsSlideSite.eq_of_tube_eq`: which points of the region lie on the tubes.
-/

noncomputable section

open Set Filter Function Metric Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Site

open Canon Cerf Bridge

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] {m : ℕ}

/-- The tube `i` of `T` is slid over the tube `j` along `Φ`, which gives `T'`, as in
`Cerf.Node.IsSlideAlong` but inside a three-manifold and with the tubes numbered alike. -/
structure IsSlideSite (T T' : Fin m → ℝ × ℂ → M) (i j : Fin m) (Φ : ℂ × ℝ → M) : Prop where
  isTubes : IsTubes T
  isTubes' : IsTubes T'
  ne : i ≠ j
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Φ slideDomain
  injOn : InjOn Φ slideDomain
  bijective : ∀ p ∈ slideDomain, Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Φ p)
  disjoint : ∀ k, k ≠ i → k ≠ j → ∀ s w, ‖w‖ ≤ 1 → T k (s, w) ∉ Φ '' slideDomain
  eq_of_ne : ∀ k, k ≠ i → T' k = T k
  planar : ∀ s w, ‖w‖ ≤ 1 → T j (s, w) = Φ (planarTube s w)
  mem_image : ∀ s w, ‖w‖ ≤ 1 → T i (s, w) ∈ Φ '' slideDomain →
    ∃ (x : ℝ) (k : ℤ), |x| < 8 ∧ s = x / 16 + k * (2 * π)
  line : ∀ (x : ℝ) (w : ℂ), |x| < 8 → ‖w‖ ≤ 1 →
    T i (x / 16, w) = Φ (⟨x, -3 + w.re / 8⟩, w.im / 8) ∧
      T' i (x / 16, w) = Φ (⟨x, slideGraph x + w.re / 8⟩, w.im / 8)
  away : ∀ s w, ‖w‖ ≤ 1 → (∀ k : ℤ, 4 / 16 ≤ |s - k * (2 * π)|) → T' i (s, w) = T i (s, w)

/-- The compact box inside the region of a slide with the margin `η`. -/
def siteBox (η : ℝ) : Set (ℂ × ℝ) :=
  {p | 1 / 2 + η ≤ ‖p.1‖ ∧ |p.1.re| ≤ 8 - η ∧ |p.1.im| ≤ 8 - η ∧ |p.2| ≤ 1 - η}

/-- Its open interior part. -/
def openBox (η : ℝ) : Set (ℂ × ℝ) :=
  {p | 1 / 2 + η < ‖p.1‖ ∧ |p.1.re| < 8 - η ∧ |p.1.im| < 8 - η ∧ |p.2| < 1 - η}

/-- The part of the box of margin `δ / 4` at the distance at most `8 - δ / 2` from the axis. -/
def siteCore (δ : ℝ) : Set (ℂ × ℝ) := siteBox (δ / 4) ∩ {p | |p.1.re| ≤ 8 - δ / 2}

/-- The region of a slide is open. -/
theorem isOpen_slideDomain : IsOpen slideDomain :=
  (isOpen_lt continuous_const continuous_fst.norm).inter
    ((isOpen_lt (Complex.continuous_re.comp continuous_fst).abs continuous_const).inter
      ((isOpen_lt (Complex.continuous_im.comp continuous_fst).abs continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)))

/-- The open box is open. -/
theorem isOpen_openBox (η : ℝ) : IsOpen (openBox η) :=
  (isOpen_lt continuous_const continuous_fst.norm).inter
    ((isOpen_lt (Complex.continuous_re.comp continuous_fst).abs continuous_const).inter
      ((isOpen_lt (Complex.continuous_im.comp continuous_fst).abs continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)))

/-- The box is compact. -/
theorem isCompact_siteBox (η : ℝ) : IsCompact (siteBox η) := by
  refine IsCompact.of_isClosed_subset ((isCompact_closedBall (0 : ℂ) (2 * (8 - η))).prod
    (isCompact_Icc (a := -(1 - η)) (b := 1 - η))) ?_ fun p hp => ⟨?_, abs_le.1 hp.2.2.2⟩
  · exact (isClosed_le continuous_const continuous_fst.norm).inter
      ((isClosed_le (Complex.continuous_re.comp continuous_fst).abs continuous_const).inter
        ((isClosed_le (Complex.continuous_im.comp continuous_fst).abs continuous_const).inter
          (isClosed_le continuous_snd.abs continuous_const)))
  · rw [mem_closedBall_zero_iff]
    linarith [Complex.norm_le_abs_re_add_abs_im p.1, hp.2.1, hp.2.2.1]

/-- The core of the box is compact. -/
theorem isCompact_siteCore (δ : ℝ) : IsCompact (siteCore δ) :=
  (isCompact_siteBox _).inter_right
    (isClosed_le (Complex.continuous_re.comp continuous_fst).abs continuous_const)

/-- A box with positive margin is inside the region. -/
theorem siteBox_subset {η : ℝ} (hη : 0 < η) : siteBox η ⊆ slideDomain :=
  fun _ hp => ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith [hp.2.2.1],
    by linarith [hp.2.2.2]⟩

/-- The open box is inside the closed one. -/
theorem openBox_subset (η : ℝ) : openBox η ⊆ siteBox η :=
  fun _ hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩

variable {T T' : Fin m → ℝ × ℂ → M} {i j : Fin m} {Φ : ℂ × ℝ → M}

/-- A point of the region on a tube lies on the tube `j` about the hole or on the part of the
tube `i` over the line. -/
theorem IsSlideSite.eq_of_tube_eq (h : IsSlideSite T T' i j Φ) {z : ℂ × ℝ} (hz : z ∈ slideDomain)
    {l : Fin m} {s : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1) (e : T l (s, w) = Φ z) :
    (l = j ∧ z = planarTube s w) ∨ (l = i ∧ ∃ (x : ℝ) (k : ℤ), |x| < 8 ∧
      s = x / 16 + k * (2 * π) ∧ z = (⟨x, -3 + w.re / 8⟩, w.im / 8)) := by
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have him := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  by_cases hj : l = j
  · subst hj
    refine Or.inl ⟨rfl, h.injOn hz ?_ (e.symm.trans (h.planar s w hw))⟩
    have hn : ‖(planarTube s w).1‖ = 1 + w.re / 8 := by
      simp only [planarTube, Complex.norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      exact abs_of_pos (by linarith)
    exact ⟨by linarith, by linarith [(Complex.abs_re_le_norm _).trans hn.le],
      by linarith [(Complex.abs_im_le_norm _).trans hn.le],
      abs_lt.2 ⟨by show _ < w.im / 8; linarith, by show w.im / 8 < _; linarith⟩⟩
  by_cases hi : l = i
  · subst hi
    obtain ⟨x, k, hx, rfl⟩ := h.mem_image s w hw (e ▸ mem_image_of_mem Φ hz)
    refine Or.inr ⟨rfl, x, k, hx, rfl, h.injOn hz ?_ ?_⟩
    · refine ⟨lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _), hx,
        abs_lt.2 ⟨by show _ < -3 + w.re / 8; linarith, by show -3 + w.re / 8 < _; linarith⟩,
        abs_lt.2 ⟨by show _ < w.im / 8; linarith, by show w.im / 8 < _; linarith⟩⟩
      show 1 / 2 < |(-3 + w.re / 8 : ℝ)|
      rw [abs_of_neg (by linarith)]
      linarith
    · rw [← e, apply_add_int (h.isTubes.periodic l), (h.line x w hx hw).1]
  · exact absurd (e ▸ mem_image_of_mem Φ hz) (h.disjoint l hi hj s w hw)

/-- A point of the region on a tube is in the core of the box or at the ends of the tube `i`. -/
theorem IsSlideSite.mem_siteCore_or (h : IsSlideSite T T' i j Φ) {δ : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 4)) {z : ℂ × ℝ} (hz : z ∈ slideDomain) {l : Fin m} {s : ℝ} {w : ℂ}
    (hw : ‖w‖ ≤ 1) (e : T l (s, w) = Φ z) :
    z ∈ siteCore δ ∩ openBox (δ / 4) ∨ ∃ x, 8 - δ / 2 < |x| ∧ l = i ∧
      z = (⟨x, -3 + w.re / 8⟩, w.im / 8) := by
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have him := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  rcases h.eq_of_tube_eq hz hw e with ⟨-, rfl⟩ | ⟨hl, x, k, -, -, rfl⟩
  · have hn : ‖(planarTube s w).1‖ = 1 + w.re / 8 := by
      simp only [planarTube, Complex.norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      exact abs_of_pos (by linarith)
    have a := (Complex.abs_re_le_norm _).trans hn.le
    have c := (Complex.abs_im_le_norm _).trans hn.le
    have d : |(planarTube s w).2| < 1 - δ / 4 :=
      abs_lt.2 ⟨by show _ < w.im / 8; linarith, by show w.im / 8 < _; linarith⟩
    exact Or.inl ⟨⟨⟨by linarith, by linarith, by linarith, d.le⟩,
      show |(planarTube s w).1.re| ≤ 8 - δ / 2 by linarith⟩,
      ⟨by linarith, by linarith, by linarith, d⟩⟩
  · rcases lt_or_ge (8 - δ / 2) |x| with hx | hx
    · exact Or.inr ⟨x, hx, hl, rfl⟩
    have c : |(-3 + w.re / 8 : ℝ)| < 4 ∧ 2 < |(-3 + w.re / 8 : ℝ)| := by
      rw [abs_of_neg (by linarith)]
      constructor <;> linarith
    have d : |(w.im / 8 : ℝ)| < 1 - δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
    have n : |(-3 + w.re / 8 : ℝ)| ≤ ‖(⟨x, -3 + w.re / 8⟩ : ℂ)‖ :=
      Complex.abs_im_le_norm ⟨x, -3 + w.re / 8⟩
    exact Or.inl ⟨⟨⟨by linarith, show |x| ≤ _ by linarith,
      show |(-3 + w.re / 8 : ℝ)| ≤ _ by linarith, d.le⟩, hx⟩,
      ⟨by linarith, show |x| < _ by linarith, show |(-3 + w.re / 8 : ℝ)| < _ by linarith, d⟩⟩

variable [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The site read in space. -/
theorem IsSlideSite.contMDiffOn_param (h : IsSlideSite T T' i j Φ) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (Φ ∘ siteCoords) (siteCoords ⁻¹' slideDomain) :=
  h.contMDiffOn.comp siteCoords.contDiff.contMDiff.contMDiffOn subset_rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- The site read in space is injective. -/
theorem IsSlideSite.injOn_param (h : IsSlideSite T T' i j Φ) :
    InjOn (Φ ∘ siteCoords) (siteCoords ⁻¹' slideDomain) :=
  h.injOn.comp siteCoords.injective.injOn (mapsTo_preimage _ _)

omit [IsManifold (𝓡 3) ∞ M] in
/-- Its differentials are bijective. -/
theorem IsSlideSite.bijective_param (h : IsSlideSite T T' i j Φ) :
    ∀ y ∈ siteCoords ⁻¹' slideDomain, Bijective (mfderiv (𝓡 3) (𝓡 3) (Φ ∘ siteCoords) y) := by
  intro y hy
  have hc : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) siteCoords y (siteCoords : E3 →L[ℝ] ℂ × ℝ) :=
    siteCoords.hasFDerivAt.hasMFDerivAt
  have hΦ := ((h.contMDiffOn _ hy).contMDiffAt (isOpen_slideDomain.mem_nhds hy)
    ).mdifferentiableAt (by simp) |>.hasMFDerivAt
  rw [(hΦ.comp y hc).mfderiv]
  exact (h.bijective _ hy).comp siteCoords.bijective

/-- The site has an inverse chart. -/
theorem IsSlideSite.exists_chart (h : IsSlideSite T T' i j Φ) :
    ∃ ψ : OpenPartialHomeomorph M E3, ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M ∧
      ψ.source = Φ '' slideDomain ∧ ∀ z ∈ slideDomain, siteCoords (ψ (Φ z)) = z := by
  obtain ⟨ψ, hψ, hsrc, -, hval, -⟩ := exists_chart_of_injOn
    (isOpen_slideDomain.preimage siteCoords.continuous) h.contMDiffOn_param h.injOn_param
    h.bijective_param
  refine ⟨ψ, hψ, ?_, fun z hz => ?_⟩
  · rw [hsrc, image_comp, image_preimage_eq _ siteCoords.surjective]
  · have := hval (siteCoords.symm z) (by simpa using hz)
    simp only [comp_apply, ContinuousLinearEquiv.apply_symm_apply] at this
    simp [this]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The images of compact sets of the region are compact. -/
theorem IsSlideSite.isCompact_image (h : IsSlideSite T T' i j Φ) {K : Set (ℂ × ℝ)}
    (hK : IsCompact K) (hKd : K ⊆ slideDomain) : IsCompact (Φ '' K) :=
  hK.image_of_continuousOn (h.contMDiffOn.continuousOn.mono hKd)

/-- The images of open sets of discs under a tube are open. -/
theorem isOpen_tube_image (hT : IsTubes T) (l : Fin m) {V : Set ℂ} (hV : IsOpen V) :
    IsOpen (T l '' (univ ×ˢ V)) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩
  obtain ⟨ψ, -, hsrc, -, hval, -⟩ := exists_chart_of_injOn (isOpen_periodWindow s)
    (contMDiff_windowMap hT l).contMDiffOn
    (injOn_windowMap (fun _ _ _ _ e => (hT.injective _ _ _ _ _ _ e).2) s)
    fun y _ => bijective_mfderiv_windowMap hT l y
  set y₀ : E3 := tubeCoords.symm (s, w)
  have hy₀ : y₀ ∈ periodWindow s := by
    have : y₀ 0 = s := by rw [← tubeCoords_fst y₀]; simp [y₀]
    simp [periodWindow, this, pi_pos]
  have hmem : T l (s, w) ∈ ψ.source := hsrc ▸ ⟨y₀, hy₀, windowMap_symm_apply l s w⟩
  have hmem' : T l (s, w) ∈ ψ ⁻¹' (tubeCoords ⁻¹' (univ ×ˢ V)) := by
    rw [← windowMap_symm_apply (T := T) l s w, mem_preimage, hval _ hy₀, mem_preimage,
      ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨trivial, hw⟩
  refine Filter.mem_of_superset ((ψ.isOpen_inter_preimage
    ((isOpen_univ.prod hV).preimage tubeCoords.continuous)).mem_nhds ⟨hmem, hmem'⟩) ?_
  rintro x ⟨hx, hx'⟩
  rw [hsrc] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [mem_preimage, hval y hy] at hx'
  exact ⟨tubeCoords y, hx', rfl⟩

variable [T2Space M] [CompactSpace M]

/-- Functions of the site and of the tubes which agree at the ends of the tube which is slid glue
to a function on the manifold whose values elsewhere lie in a given convex set. -/
theorem IsSlideSite.exists_glue (h : IsSlideSite T T' i j Φ) {δ r : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 4)) (hr : r < 1) {Fs : ℂ × ℝ → ℝ}
    (hFs : ContDiffOn ℝ ∞ Fs slideDomain) {Fo : ℂ → ℝ} (hFo : ContDiff ℝ ∞ Fo)
    (hagree : ∀ x w, 8 - δ / 2 < |x| → |x| < 8 → ‖w‖ ≤ 1 →
      Fs (⟨x, -3 + w.re / 8⟩, w.im / 8) = Fo w)
    {S : Set ℝ} (hS : Convex ℝ S) {c : ℝ} (hc : c ∈ S)
    (hSs : ∀ z ∈ slideDomain, z ∉ siteBox (δ / 4) → Φ z ∉ tubeDomain T r → Fs z ∈ S)
    (hSo : ∀ w, r < ‖w‖ → ‖w‖ < 1 → Fo w ∈ S) :
    ∃ F : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F ∧ (∀ z ∈ siteBox (δ / 4), F (Φ z) = Fs z) ∧
      (∀ l s w, ‖w‖ ≤ r → T l (s, w) ∉ Φ '' siteCore δ → F (T l (s, w)) = Fo w) ∧
      ∀ x, x ∉ Φ '' siteBox (δ / 4) → x ∉ tubeDomain T r → F x ∈ S := by
  have hT := h.isTubes
  set K := Φ '' siteBox (δ / 4)
  have hη : 0 < δ / 4 := by linarith [hδ.1]
  have hKc : IsClosed K :=
    (h.isCompact_image (isCompact_siteBox _) (siteBox_subset hη)).isClosed
  have hTc : IsClosed (tubeDomain T r) := isClosed_iUnion_of_finite fun l =>
    (isCompact_tube_image (hT.contMDiff l).continuous (hT.periodic l) r).isClosed
  set t : M → Set ℝ := fun x => {v | (∀ z ∈ siteBox (δ / 4), Φ z = x → v = Fs z) ∧
    (∀ l s w, ‖w‖ ≤ r → T l (s, w) = x → x ∉ Φ '' siteCore δ → v = Fo w) ∧
    (x ∉ K → x ∉ tubeDomain T r → v ∈ S)}
  have ht : ∀ x, Convex ℝ (t x) := fun x u hu v hv a b ha hb hab => by
    refine ⟨fun z hz e => ?_, fun l s w hw e hn => ?_, fun h₁ h₂ =>
      hS (hu.2.2 h₁ h₂) (hv.2.2 h₁ h₂) ha hb hab⟩
    · rw [hu.1 z hz e, hv.1 z hz e, ← add_smul, hab, one_smul]
    · rw [hu.2.1 l s w hw e hn, hv.2.1 l s w hw e hn, ← add_smul, hab, one_smul]
  obtain ⟨F, hF⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) (𝓡 3) ht
    fun x₀ => by
    by_cases hK : x₀ ∈ K
    · obtain ⟨ψ, hψ, hsrc, hval⟩ := h.exists_chart
      have hm : x₀ ∈ ψ.source := hsrc ▸ image_mono (siteBox_subset hη) hK
      refine ⟨ψ.source, ψ.open_source.mem_nhds hm, fun x => Fs (siteCoords (ψ x)), ?_,
        fun x hx => ?_⟩
      · refine ContMDiffOn.comp (t := slideDomain) hFs.contMDiffOn
          (siteCoords.contDiff.contMDiff.comp_contMDiffOn
            (contMDiffOn_of_mem_maximalAtlas hψ)) fun x hx => ?_
        rw [hsrc] at hx
        obtain ⟨z, hz, rfl⟩ := hx
        show siteCoords (ψ (Φ z)) ∈ slideDomain
        rwa [hval z hz]
      · rw [hsrc] at hx
        obtain ⟨z, hz, rfl⟩ := hx
        refine ⟨fun z' hz' e => ?_, fun l s w hw e hn => ?_, fun h₁ h₂ => ?_⟩ <;>
          simp only [hval z hz]
        · rw [h.injOn (siteBox_subset hη hz') hz e]
        · rcases h.mem_siteCore_or hδ hz (hw.trans hr.le) e with hc' | ⟨x, hx, -, rfl⟩
          · exact absurd (mem_image_of_mem Φ hc'.1) hn
          · exact hagree x w hx hz.2.1 (hw.trans hr.le)
        · exact hSs z hz (fun hzb => h₁ (mem_image_of_mem Φ hzb)) h₂
    by_cases hT₀ : x₀ ∈ tubeDomain T r
    · obtain ⟨l, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hT₀
      have hw1 : ‖w‖ < 1 := (mem_closedBall_zero_iff.1 hw).trans_lt hr
      obtain ⟨ψ, hψ, hsrc, -, hval, -⟩ := exists_chart_of_injOn (isOpen_periodWindow s)
        (contMDiff_windowMap hT l).contMDiffOn
        (injOn_windowMap (fun _ _ _ _ e => (hT.injective _ _ _ _ _ _ e).2) s)
        fun y _ => bijective_mfderiv_windowMap hT l y
      have hy₀ : tubeCoords.symm (s, w) ∈ periodWindow s := by
        have : (tubeCoords.symm (s, w) : E3) 0 = s := by
          rw [← tubeCoords_fst (tubeCoords.symm (s, w))]; simp
        simp [periodWindow, this, pi_pos]
      refine ⟨(ψ.source ∩ T l '' (univ ×ˢ ball (0 : ℂ) 1)) ∩ Kᶜ, Filter.inter_mem
        (Filter.inter_mem (ψ.open_source.mem_nhds ?_)
          ((isOpen_tube_image hT l isOpen_ball).mem_nhds
            ⟨(s, w), ⟨trivial, mem_ball_zero_iff.2 hw1⟩, rfl⟩))
        (hKc.isOpen_compl.mem_nhds hK), fun x => Fo (tubeCoords (ψ x)).2, ?_, fun x hx => ?_⟩
      · exact hsrc ▸ ⟨_, hy₀, windowMap_symm_apply l s w⟩
      · exact ((hFo.comp (contDiff_snd.comp tubeCoords.contDiff)).contMDiff.comp_contMDiffOn
          (contMDiffOn_of_mem_maximalAtlas hψ)).mono fun x hx => hx.1.1
      · obtain ⟨⟨hxs, ⟨⟨s', w'⟩, ⟨-, hw'⟩, e'⟩⟩, hxK⟩ := hx
        rw [hsrc] at hxs
        obtain ⟨y, hy, rfl⟩ := hxs
        simp only [hval y hy]
        have hy' : (tubeCoords y).2 = w' := (hT.injective _ _ _ _ _ _ e').2.1.symm
        refine ⟨fun z hz e => absurd ⟨z, hz, e⟩ hxK, fun k s'' w'' _ e _ => ?_, fun _ h₂ => ?_⟩
        · exact (congrArg Fo (hT.injective _ _ _ _ _ _ e).2.1).symm
        · rw [hy']
          refine hSo w' (not_le.1 fun hle => h₂ ?_) (mem_ball_zero_iff.1 hw')
          exact mem_iUnion.2 ⟨l, ⟨(s', w'), ⟨trivial, mem_closedBall_zero_iff.2 hle⟩, e'⟩⟩
    · refine ⟨Kᶜ ∩ (tubeDomain T r)ᶜ, Filter.inter_mem (hKc.isOpen_compl.mem_nhds hK)
        (hTc.isOpen_compl.mem_nhds hT₀), fun _ => c, contMDiffOn_const, fun x hx => ?_⟩
      refine ⟨fun z hz e => absurd ⟨z, hz, e⟩ hx.1, fun l s w hw e _ => ?_, fun _ _ => hc⟩
      refine absurd (mem_iUnion.2 ⟨l, ?_⟩) hx.2
      exact ⟨(s, w), ⟨trivial, mem_closedBall_zero_iff.2 hw⟩, e⟩
  exact ⟨F, F.contMDiff, fun z hz => (hF _).1 z hz rfl, fun l s w hw hn =>
    (hF _).2.1 l s w hw rfl hn, fun x => (hF x).2.2⟩

end HandleCalculus.Site

end
