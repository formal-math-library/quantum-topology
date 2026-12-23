/-
Surfaces with a given slice along a half-plane span a finite-dimensional space.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.PictureStrip
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Straighten
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Upper

/-!
# Surfaces with a given slice

Consider dotted surfaces that are, near a half-plane, the surface of revolution of a picture without
closed components.  In polar coordinates a large paraboloid around the opposite half-plane contains
everything in which these surfaces differ, and they meet it in one circle for each component of the
picture.  So their classes span a space of dimension at most `2 ^ N`, where `N` is the number of
components.

## Main definitions

* `FurtherNotions.AnnularCobordism.tilt C`: the coordinates of space given by the paraboloid.

## Main results

* `FurtherNotions.AnnularCobordism.exists_span_of_slices`
-/

open Set TopologicalSpace Function Manifold Jordan
open scoped ContDiff Topology Real

noncomputable section

namespace FurtherNotions.AnnularCobordism

/-- The coordinates of space in which a paraboloid is the plane at height `0`. -/
def tilt (C : ℝ) (q : ℂ × ℝ) : ℂ × ℝ := (parabolaFold C q.1 + q.2, q.1.re)

/-- The inverse coordinates. -/
def untilt (C : ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  (⟨q.2, q.1.im⟩, q.1.re - q.2 ^ 2 - q.1.im ^ 2 + C)

/-- The coordinates of the inverse coordinates are the identity. -/
theorem tilt_untilt (C : ℝ) (q : ℂ × ℝ) : tilt C (untilt C q) = q := by
  refine Prod.ext (Complex.ext ?_ ?_) rfl
  · simp only [tilt, untilt, parabolaFold, Complex.add_re, Complex.ofReal_re]
    ring
  · simp only [tilt, untilt, parabolaFold, Complex.add_im, Complex.ofReal_im, add_zero]

/-- The inverse coordinates of the coordinates are the identity. -/
theorem untilt_tilt (C : ℝ) (q : ℂ × ℝ) : untilt C (tilt C q) = q := by
  refine Prod.ext (Complex.ext rfl ?_) ?_
  · simp [tilt, untilt, parabolaFold]
  · simp only [tilt, untilt, parabolaFold, Complex.add_re, Complex.ofReal_re, Complex.add_im,
      Complex.ofReal_im]
    ring

/-- The window around a half-plane, taken in the coordinates of a paraboloid, is a window in the
slab over the annulus. -/
theorem isWindow_tilt (θ C : ℝ) : IsWindow (slab annulus) (polarWindow θ ∘ tilt C) :=
  (isWindow_polarWindow θ).comp_of_inverse
    ((((contDiff_parabolaFold C).comp contDiff_fst).add (Complex.ofRealCLM.contDiff.comp
      contDiff_snd)).prodMk (Complex.reCLM.contDiff.comp contDiff_fst))
    ((Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_snd.prodMk
      (Complex.imCLM.contDiff.comp contDiff_fst))).prodMk
        ((((Complex.reCLM.contDiff.comp contDiff_fst).sub (contDiff_snd.pow 2)).sub
          ((Complex.imCLM.contDiff.comp contDiff_fst).pow 2)).add contDiff_const))
    (untilt_tilt C) (tilt_untilt C)

variable {n m : ℕ} {k : Type*} [CommRing k]

/-- Outside a compact part of the window around the half-plane at the angle `θ` the surface `V` is
the surface of revolution of `α`, without dots. -/
structure IsRoundOff (α : Picture n m) (θ R : ℝ) (V : DottedSurface (roundCurve n) (roundCurve m)) :
    Prop where
  mem_iff : ∀ q ∉ polarWindow θ '' {p | |p.1.im| < R ∧ |p.2| < R},
    (q ∈ revolve α.carrier ↔ q ∈ V.carrier) ∧ q ∉ V.dots
  abs_re_le : ∀ p, polarWindow θ p ∈ V.carrier → |p.1.re| ≤ R

/-- A surface that is round outside a part of the window is round outside every larger part. -/
theorem IsRoundOff.mono {α : Picture n m} {θ R R' : ℝ}
    {V : DottedSurface (roundCurve n) (roundCurve m)} (h : IsRoundOff α θ R V) (hR : R ≤ R') :
    IsRoundOff α θ R' V :=
  ⟨fun q hq => h.mem_iff q fun ⟨p, hp, hpq⟩ => hq ⟨p, ⟨hp.1.trans_le hR, hp.2.trans_le hR⟩, hpq⟩,
    fun p hp => (h.abs_re_le p hp).trans hR⟩

/-- A surface that is the surface of revolution of a picture near a half-plane is so outside a
compact part of the window around the opposite half-plane. -/
theorem exists_isRoundOff {α : Picture n m} {θ δ : ℝ}
    {V : DottedSurface (roundCurve n) (roundCurve m)} (hδ : 0 < δ)
    (hV : IsProductNear (polarWindow θ) (halfPlane ⁻¹' α.carrier) δ V) :
    ∃ R, IsRoundOff α (θ + π) R V := by
  obtain ⟨R₁, h₁⟩ := exists_standard V
  obtain ⟨R₂, h₂⟩ := exists_standard α.surface
  have hw := isWindow_polarWindow (θ + π)
  obtain ⟨R₃, h₃⟩ := ((V.finite_dots.preimage hw.injective.injOn).image
    fun p : ℂ × ℝ => |p.1.im|).bddAbove
  set R := max (max R₁ R₂) (max R₃ δ⁻¹) + 1
  have hR : R₁ < R ∧ R₂ < R ∧ R₃ < R ∧ δ⁻¹ < R := by
    have h1 := le_max_left (max R₁ R₂) (max R₃ δ⁻¹)
    have h2 := le_max_right (max R₁ R₂) (max R₃ δ⁻¹)
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith [le_max_left R₁ R₂, le_max_right R₁ R₂, le_max_left R₃ δ⁻¹, le_max_right R₃ δ⁻¹]
  refine ⟨R, fun q hq => ?_, fun p hp => ((h₁ _ _).1 hp).trans hR.1.le⟩
  have hdots : q ∉ V.carrier → q ∉ V.dots := fun h hd => h (V.dots_subset hd).1
  by_cases hqs : q ∈ slab annulus
  · rcases exists_polarWindow θ hqs with ⟨x, rfl⟩ | ⟨x, u, rfl⟩
    · have h1 := hV x 0 (by rwa [abs_zero])
      exact ⟨polarWindow_mem_revolve.trans h1.1.symm, h1.2⟩
    · have h1 : ¬ (|x.im| < R ∧ |u| < R) := fun h => hq ⟨_, h, rfl⟩
      rw [not_and_or, not_lt, not_lt] at h1
      rcases h1 with h1 | h1
      · refine ⟨?_, fun hd => ?_⟩
        · rcases le_abs'.1 h1 with h | h
          · exact ((h₂ _ x).2.1 (by linarith)).trans ((h₁ _ x).2.1 (by linarith)).symm
          · exact ((h₂ _ x).2.2 (by linarith)).trans ((h₁ _ x).2.2 (by linarith)).symm
        · have h3 : |x.im| ≤ R₃ := h₃ ⟨(x, u), hd, rfl⟩
          linarith
      · have hu : 0 < |u| := (inv_pos.2 hδ).trans (hR.2.2.2.trans_le h1)
        rw [polarWindow_add_pi θ x (abs_pos.1 hu)]
        have h2 := hV x (-u⁻¹) (by
          rw [abs_neg, abs_inv]
          exact inv_lt_of_inv_lt₀ hδ (hR.2.2.2.trans_le h1))
        exact ⟨polarWindow_mem_revolve.trans h2.1.symm, h2.2⟩
  · by_cases hq0 : q.1 = 0
    · have key : ∀ W : DottedSurface (roundCurve n) (roundCurve m), q ∉ W.carrier := fun W hqW => by
        obtain ⟨a, b, ha, hW⟩ := exists_norm_bounds W
        have := (hW q hqW).1
        rw [hq0, norm_zero] at this
        linarith
      exact ⟨iff_of_false (key α.surface) (key V), hdots (key V)⟩
    · have hq2 : q.2 ∉ Ioo (0 : ℝ) 1 := fun h => hqs ⟨hq0, h⟩
      refine ⟨?_, fun hd => hq2 (V.dots_subset hd).2.2⟩
      obtain ⟨ε, hε, hcol⟩ := V.exists_collar
      obtain ⟨ε', hε', hcol'⟩ := α.surface.exists_collar
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hq2
      rcases hq2 with h | h
      · exact ((hcol' q.1 q.2).1 (by linarith)).trans ((hcol q.1 q.2).1 (by linarith)).symm
      · exact ((hcol' q.1 q.2).2 (by linarith)).trans ((hcol q.1 q.2).2 (by linarith)).symm

section Move

variable {M : Opens ℂ} {C D : Curve M} {e : ℂ × ℝ → ℂ × ℝ} {Ψ : ℝ → ℂ × ℝ → ℂ × ℝ} {η δ : ℝ}
  {W V : DottedSurface C D}

/-- An isotopy near a slice preserves agreement below it. -/
theorem AgreeBelow.move (he : IsWindow (slab M) e) (h : AgreeBelow e η W V)
    (hΨ : IsSupportedFamily (e '' {q | |q.2| < η}) Ψ) (hΨM : IsSupportedFamily (slab M) Ψ)
    (hδ : δ ≤ η) : AgreeBelow e δ (W.move hΨM) (V.move hΨM) := by
  intro p hp
  obtain ⟨q, rfl⟩ := (hΨ.bijective 1).2 p
  have hq : q ∉ e '' {q | η ≤ q.2} := by
    rintro ⟨y, hy, rfl⟩
    have hy' : η ≤ y.2 := hy
    rw [hΨ.eq_of_notMem 1 fun ⟨z, hz, hzy⟩ => by
      rw [he.injective hzy] at hz
      exact (lt_of_abs_lt hz).not_ge hy'] at hp
    exact hp ⟨y, hδ.trans hy', rfl⟩
  have hi := (hΨ.bijective 1).1
  exact ⟨hi.mem_set_image.trans ((h q hq).1.trans hi.mem_set_image.symm),
    hi.mem_set_image.trans ((h q hq).2.trans hi.mem_set_image.symm)⟩

/-- An isotopy near a slice preserves compactness above it. -/
theorem isCompactAbove_move (he : IsWindow (slab M) e) {K : Set (ℂ × ℝ)} (hK : IsCompact K)
    (hVK : ∀ q, -η < q.2 → e q ∈ V.carrier → q ∈ K) (hη : 0 < η)
    (hΨ : IsSupportedFamily (e '' {q | |q.2| < η}) Ψ) (hΨM : IsSupportedFamily (slab M) Ψ) :
    IsCompactAbove e (V.move hΨM) := by
  have hr : ∀ v ∈ range e, Ψ 1 v ∈ range e := fun v hv =>
    (hΨ.mono (image_subset_range _ _)).mapsTo 1 hv
  have hK' : IsCompact (e ⁻¹' (Ψ 1 '' (e '' K))) :=
    (he.isOpenEmbedding.isInducing.isCompact_preimage_iff (by
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact hr _ (mem_range_self y))).2
      ((hK.image he.contDiff.continuous).image (hΨ.contDiff 1).continuous)
  refine ⟨K ∪ e ⁻¹' (Ψ 1 '' (e '' K)), hK.union hK', fun q hq0 ⟨v, hv, hvq⟩ => ?_⟩
  by_cases hvO : v ∈ e '' {q | |q.2| < η}
  · obtain ⟨y, hy, rfl⟩ := hvO
    exact Or.inr ⟨_, ⟨y, hVK y (neg_lt_of_abs_lt hy) hv, rfl⟩, hvq⟩
  · rw [hΨ.eq_of_notMem 1 hvO] at hvq
    exact Or.inl (hVK q (by linarith) (hvq ▸ hv))

end Move

/-- **Surfaces with a given slice.** -/
theorem exists_span_of_slices (α : Picture n m)
    (hα : ∀ p ∈ α.carrier, ¬ IsCompact (connectedComponentIn α.carrier p)) {θ : ℝ}
    {𝒱 : Set (DottedSurface (roundCurve n) (roundCurve m))} (h𝒱 : 𝒱.Finite)
    (h : ∀ V ∈ 𝒱, ∃ δ, 0 < δ ∧ IsProductNear (polarWindow θ) (halfPlane ⁻¹' α.carrier) δ V) :
    ∃ a : Set (Mor k (roundCurve n) (roundCurve m)), a.Finite ∧
      a.ncard ≤ 2 ^ (connectedComponentIn α.carrier '' α.carrier).ncard ∧
      ∀ V ∈ 𝒱, cls k V ∈ Submodule.span k a := by
  set A := halfPlane ⁻¹' α.carrier with hA
  -- a large paraboloid
  have hr : ∀ V ∈ 𝒱, ∃ R, IsRoundOff α (θ + π) R V := fun V hV => by
    obtain ⟨δ, hδ, hVδ⟩ := h V hV
    exact exists_isRoundOff hδ hVδ
  choose! r hr using hr
  obtain ⟨R₁, hR₁⟩ := (h𝒱.image r).bddAbove
  obtain ⟨R₂, hR₂⟩ := α.exists_isVerticalFrom
  set R := max (max R₁ R₂) 0
  have hR0 : 0 ≤ R := le_max_right _ _
  have hAR : IsVerticalFrom A R := hR₂ R ((le_max_right _ _).trans (le_max_left _ _))
  have hVR : ∀ V ∈ 𝒱, IsRoundOff α (θ + π) R V := fun V hV => (hr V hV).mono
    ((hR₁ (mem_image_of_mem r hV)).trans ((le_max_left _ _).trans (le_max_left _ _)))
  set C := 2 * R ^ 2 + R + 1
  set e := polarWindow (θ + π) ∘ tilt C
  have he : IsWindow (slab annulus) e := isWindow_tilt _ _
  have hle' : ∀ q : ℂ × ℝ, |(tilt C q).1.re| ≤ R → q.1.re ^ 2 + q.1.im ^ 2 + q.2 ≤ C + R :=
    fun q hq => by
      have h1 : (tilt C q).1.re = q.1.re ^ 2 + q.1.im ^ 2 - C + q.2 := by simp [tilt, parabolaFold]
      linarith [(abs_le.1 hq).2]
  have hle : ∀ (x : ℂ) (s : ℝ), (tilt C (x, s)).1 ∈ A → x.re ^ 2 + x.im ^ 2 + s ≤ C + R :=
    fun x s hx => hle' (x, s) (hAR.abs_re_le _ hx)
  have hbelow : ∀ V ∈ 𝒱, AgreeBelow e 1 α.surface V := fun V hV q hq => by
    by_cases hqR : q ∈ polarWindow (θ + π) '' {p | |p.1.im| < R ∧ |p.2| < R}
    · obtain ⟨p, ⟨hp1, hp2⟩, rfl⟩ := hqR
      have h1 : ¬ 1 ≤ (untilt C p).2 := fun h1 => hq ⟨untilt C p, h1,
        congrArg (polarWindow (θ + π)) (tilt_untilt C p)⟩
      have h2 : R < |p.1.re| := by
        have h3 : p.1.re - p.2 ^ 2 - p.1.im ^ 2 + C < 1 := not_le.1 h1
        have h4 : p.2 ^ 2 < R ^ 2 := sq_lt_sq' (neg_lt_of_abs_lt hp2) (lt_of_abs_lt hp2)
        have h5 : p.1.im ^ 2 < R ^ 2 := sq_lt_sq' (neg_lt_of_abs_lt hp1) (lt_of_abs_lt hp1)
        exact lt_abs.2 (Or.inr (by linarith))
      have h3 : polarWindow (θ + π) p ∉ V.carrier := fun h3 =>
        h2.not_ge ((hVR V hV).abs_re_le p h3)
      exact ⟨iff_of_false (fun h4 => h2.not_ge (hAR.abs_re_le _ (polarWindow_mem_revolve.1 h4))) h3,
        iff_of_false (notMem_empty _) fun h4 => h3 (V.dots_subset h4).1⟩
    · have h1 := (hVR V hV).mem_iff q hqR
      exact ⟨h1.1, iff_of_false (notMem_empty _) h1.2⟩
  -- the surface of revolution is straightened near the paraboloid
  obtain ⟨g, hg⟩ := α.exists_isSubmersiveLevelSet
  have hts : ContDiff ℝ ∞ fun q : ℂ × ℝ => (tilt C q).1 := ((contDiff_parabolaFold C).comp
    contDiff_fst).add (Complex.ofRealCLM.contDiff.comp contDiff_snd)
  have ht0 : ∀ x, (tilt C (x, 0)).1 = parabolaFold C x := fun x => by simp [tilt]
  have hC0 : 0 ≤ C + R + 1 := by positivity
  set K : Set ℂ := Icc (-(C + R + 1)) (C + R + 1) ×ℂ Icc (-(C + R + 1)) (C + R + 1)
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hKle : ∀ x : ℂ, x.re ^ 2 + x.im ^ 2 ≤ C + R + 1 → x ∈ K := fun x hx => by
    have h1 : 1 ≤ C + R + 1 := by
      have : 0 ≤ C := by positivity
      linarith
    exact ⟨abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x.im]) hC0),
      abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x.re]) hC0)⟩
  have hout : ∀ x ∉ K, ∀ s, |s| < 1 → (tilt C (x, s)).1 ∉ A := fun x hx s hs h1 => by
    have h2 := hle x s h1
    have h3 := (abs_lt.1 hs).1
    exact hx (hKle x (by linarith))
  have hO : IsOpen {q : ℂ × ℝ | |q.2| < 1} := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨Ψ, δ, hΨ, hδ, hΨX⟩ := exists_isSupportedFamily_straighten he (X := revolve α.carrier)
    (G := fun q => g (tilt C q).1) (hg.contDiff.comp hts)
    (fun q =>
      (polarWindow_mem_revolve (x := (tilt C q).1) (s := (tilt C q).2)).trans (hg.mem_iff _))
    hK one_pos (fun x hx s hs => by
      simp only [← hg.mem_iff]
      exact iff_of_false (hout x hx s hs) (hout x hx 0 (by simp)))
    (fun x _ hx => by
      simp only [ht0] at hx ⊢
      exact hAR.fderiv_fold_ne_zero hR0 (by nlinarith [sq_nonneg R]) hg hx) hO (by
      rintro ⟨x, s⟩ hq
      obtain rfl : s = 0 := hq.2
      show |(0 : ℝ)| < 1
      simp)
  have hΨM : IsSupportedFamily (slab annulus) Ψ :=
    hΨ.mono ((image_subset_range _ _).trans he.range_subset)
  -- it meets the paraboloid in circles
  have hXc : IsCompact (parabolaFold C ⁻¹' A) := hK.of_isClosed_subset
    ((α.isClosed.preimage continuous_halfPlane).preimage (contDiff_parabolaFold C).continuous)
    fun x hx => hKle x (by
      have h1 := hle x 0 (by rwa [ht0])
      linarith)
  obtain ⟨𝒞, hf, hU, hd, h𝒞⟩ := PlaneCurve.exists_circles hXc fun x hx =>
    ⟨univ, fun x => g (parabolaFold C x), isOpen_univ, mem_univ x,
      (hg.contDiff.comp (contDiff_parabolaFold C)).contDiffOn, hAR.fderiv_fold_ne_zero hR0
        (by nlinarith [sq_nonneg R]) hg ((hg.mem_iff _).1 hx), by
        congr 1
        exact Set.ext fun x => hg.mem_iff _⟩
  replace h𝒞 : ∀ K ∈ 𝒞, IsSmoothCircle K := h𝒞
  have hcount := hAR.ncard_le_of_fold (α.isClosed.preimage continuous_halfPlane) hR0
    (by nlinarith [sq_nonneg R] : R ^ 2 + R ≤ C)
    (fun x hx => (α.isCompact_component_iff hx).not.2 (hα _ hx))
    α.ncard_components_le.1 hf hd h𝒞 hU
  obtain ⟨a, ha, hac, has⟩ := exists_span_below (k := k) he hf hd h𝒞
    (α.surface.move hΨM) (δ := min δ 1) (lt_min hδ one_pos) fun x s hs => by
      rw [hU]
      refine ⟨(hΨX x s (hs.trans_le (min_le_left _ _))).trans ?_, ?_⟩
      · rw [ht0]
        exact (hg.mem_iff _).symm
      · exact fun ⟨_, h, _⟩ => h
  refine ⟨a, ha, hac.trans (Nat.pow_le_pow_right two_pos
    (hcount.trans α.ncard_components_le.2)), fun V hV => ?_⟩
  rw [← cls_move V hΨM]
  refine has _ ((hbelow V hV).move he hΨ hΨM (min_le_right _ _)) (isCompactAbove_move he
    (hK.prod (isCompact_Icc (a := -1) (b := C + R))) (fun q hq hqV => ?_) one_pos hΨ hΨM)
  have h1 := hle' q ((hVR V hV).abs_re_le (tilt C q) hqV)
  exact ⟨hKle q.1 (by linarith), hq.le, by nlinarith [sq_nonneg q.1.re, sq_nonneg q.1.im]⟩

end FurtherNotions.AnnularCobordism
