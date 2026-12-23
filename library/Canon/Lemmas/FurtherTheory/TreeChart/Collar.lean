/-
Charts of the ball near a part of the sphere times an interval.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.SphereGerm
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Charts that reach the sphere

A map `Φ` of a neighbourhood of `Q × [0, 1]`, `Q` a compact set of `ℝ³`, into `ℝ⁴` that is an
embedding there, with the top in the unit sphere and the rest in the open ball, is determined by
its top up to diffeomorphisms of `ℝ⁴` that fix the sphere.

## Main definitions and results

* `FurtherTheory.TreeChart.IsCollarChart Q U Φ`: such a map, smooth on the open set `U`.
* `FurtherTheory.TreeChart.IsCollarChart.exists_supportedFamily`: two with the same top.
-/

open Set Function Filter Metric
open scoped ContDiff Topology InnerProductSpace

noncomputable section

namespace FurtherTheory.TreeChart

/-- `ℝ³`. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The map `Φ` is an embedding near `Q × [0, 1]`, with top in the unit sphere and the rest in the
open ball. -/
structure IsCollarChart (Q : Set R3) (U : Set (R3 × ℝ)) (Φ : R3 × ℝ → R4) : Prop where
  isCompact : IsCompact Q
  isOpen : IsOpen U
  subset : Q ×ˢ Icc (0 : ℝ) 1 ⊆ U
  contDiffOn : ContDiffOn ℝ ∞ Φ U
  injOn : InjOn Φ (Q ×ˢ Icc (0 : ℝ) 1)
  bijective : ∀ q ∈ Q ×ˢ Icc (0 : ℝ) 1, Bijective (fderiv ℝ Φ q)
  norm_top : ∀ x, (x, (1 : ℝ)) ∈ U → ‖Φ (x, 1)‖ = 1
  norm_lt : ∀ x ∈ Q, ∀ t ∈ Ico (0 : ℝ) 1, ‖Φ (x, t)‖ < 1

namespace IsCollarChart

variable {Q : Set R3} {U U' : Set (R3 × ℝ)} {Φ Ψ : R3 × ℝ → R4}

/-- The compact set. -/
theorem isCompact_prod (h : IsCollarChart Q U Φ) : IsCompact (Q ×ˢ Icc (0 : ℝ) 1) :=
  h.isCompact.prod isCompact_Icc

theorem contDiffAt (h : IsCollarChart Q U Φ) {q : R3 × ℝ} (hq : q ∈ U) : ContDiffAt ℝ ∞ Φ q :=
  h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hq)

theorem differentiableAt (h : IsCollarChart Q U Φ) {q : R3 × ℝ} (hq : q ∈ U) :
    DifferentiableAt ℝ Φ q :=
  (h.contDiffAt hq).differentiableAt (by simp)

/-- The local inverse. -/
theorem exists_openPartialHomeomorph (h : IsCollarChart Q U Φ) :
    ∃ e : OpenPartialHomeomorph (R3 × ℝ) R4, Q ×ˢ Icc (0 : ℝ) 1 ⊆ e.source ∧ e.source ⊆ U ∧
      ⇑e = Φ ∧ ContDiffOn ℝ ∞ e.symm e.target ∧ ∀ q ∈ e.source, Bijective (fderiv ℝ Φ q) := by
  have hr : Module.finrank ℝ R4 = Module.finrank ℝ (R3 × ℝ) := by simp
  let Λ : R4 ≃L[ℝ] R3 × ℝ := ContinuousLinearEquiv.ofFinrankEq hr
  have hd : ∀ y, Λ y ∈ U → fderiv ℝ (Φ ∘ Λ) y = (fderiv ℝ Φ (Λ y)).comp (Λ : R4 →L[ℝ] R3 × ℝ) :=
    fun y hy => ((h.differentiableAt hy).hasFDerivAt.comp y Λ.hasFDerivAt).fderiv
  obtain ⟨e, h1, h2, h3, -, h5, h6⟩ :=
    FloerLinks.LinkedBall.exists_openPartialHomeomorph_of_compact
    (K := Λ ⁻¹' (Q ×ˢ Icc (0 : ℝ) 1)) (W := Λ ⁻¹' U) (g := Φ ∘ Λ)
    (Λ.toHomeomorph.isCompact_preimage.2 h.isCompact_prod) (h.isOpen.preimage Λ.continuous)
    (preimage_mono h.subset) (h.contDiffOn.comp Λ.contDiff.contDiffOn fun _ hy => hy)
    (fun a ha b hb e => Λ.injective (h.injOn ha hb e))
    (fun y hy => by
      rw [hd y (h.subset hy)]
      exact (h.bijective _ hy).comp Λ.bijective)
  refine ⟨Λ.symm.toHomeomorph.toOpenPartialHomeomorph.trans e, fun q hq => ?_, fun q hq => ?_, ?_,
    ?_, fun q hq => ?_⟩
  · have : Λ.symm q ∈ e.source := h1 (by simpa using hq)
    simpa using this
  · have : Λ.symm q ∈ e.source := by simpa using hq
    simpa using h2 this
  · funext q
    have : e (Λ.symm q) = Φ q := by rw [h3]; simp
    simpa using this
  · have : ContDiffOn ℝ ∞ (Λ ∘ e.symm) e.target := Λ.contDiff.comp_contDiffOn h5
    simpa using this
  · have hq' : Λ.symm q ∈ e.source := by simpa using hq
    have hb := h6 _ hq'
    rw [hd _ (h2 hq')] at hb
    have : Bijective (fderiv ℝ Φ (Λ (Λ.symm q))) := by
      have e' : ⇑(fderiv ℝ Φ (Λ (Λ.symm q))) =
          ⇑((fderiv ℝ Φ (Λ (Λ.symm q))).comp (Λ : R4 →L[ℝ] R3 × ℝ)) ∘ Λ.symm := by
        funext v
        simp
      rw [e']
      exact hb.comp Λ.symm.bijective
    simpa using this

/-- The derivative of the squared norm along a line. -/
theorem hasDerivAt_norm_sq (h : IsCollarChart Q U Φ) {q : R3 × ℝ} (hq : q ∈ U) (w : R3 × ℝ) :
    HasDerivAt (fun s : ℝ => ‖Φ (q + s • w)‖ ^ 2) (2 * ⟪Φ q, fderiv ℝ Φ q w⟫_ℝ) 0 := by
  have hl : HasDerivAt (fun s : ℝ => q + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
  have := ((h.differentiableAt hq).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).norm_sq
  simpa using this

/-- At the top the outward part of a vector comes from its height. -/
theorem inner_fderiv (h : IsCollarChart Q U Φ) {x : R3} (hU : (x, (1 : ℝ)) ∈ U) (w : R3 × ℝ) :
    ⟪Φ (x, 1), fderiv ℝ Φ (x, 1) w⟫_ℝ = w.2 * ⟪Φ (x, 1), fderiv ℝ Φ (x, 1) (0, 1)⟫_ℝ := by
  have hhor : ⟪Φ (x, 1), fderiv ℝ Φ (x, 1) (w.1, 0)⟫_ℝ = 0 := by
    have hc : (fun s : ℝ => ‖Φ ((x, 1) + s • (w.1, (0 : ℝ)))‖ ^ 2) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
      have hcont : Continuous fun s : ℝ => (x, (1 : ℝ)) + s • (w.1, (0 : ℝ)) := by fun_prop
      filter_upwards [hcont.continuousAt.preimage_mem_nhds
        (h.isOpen.mem_nhds (by simpa using hU))] with s hs
      have hs' : (x + s • w.1, (1 : ℝ)) ∈ U := by simpa using hs
      have := h.norm_top _ hs'
      simp [this]
    have := (h.hasDerivAt_norm_sq hU (w.1, 0)).unique
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hc)
    linarith
  have hw' : w = (w.1, 0) + w.2 • ((0 : R3), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hw', map_add, map_smul, inner_add_right, inner_smul_right, hhor, zero_add]

/-- At the top the height grows outwards. -/
theorem inner_pos (h : IsCollarChart Q U Φ) {x : R3} (hx : x ∈ Q) :
    0 < ⟪Φ (x, 1), fderiv ℝ Φ (x, 1) (0, 1)⟫_ℝ := by
  have hmem : (x, (1 : ℝ)) ∈ Q ×ˢ Icc (0 : ℝ) 1 := ⟨hx, by simp⟩
  have hU := h.subset hmem
  have h1 := h.norm_top x hU
  have hge : 0 ≤ ⟪Φ (x, 1), fderiv ℝ Φ (x, 1) (0, 1)⟫_ℝ := by
    by_contra hneg
    have hneg' : 2 * ⟪Φ (x, 1), fderiv ℝ Φ (x, 1) (0, 1)⟫_ℝ < 0 := by linarith [not_le.1 hneg]
    have hsub : Iio (0 : ℝ) ⊆ {0}ᶜ := fun s hs => ne_of_lt hs
    have hev := ((hasDerivAt_iff_tendsto_slope.1 (h.hasDerivAt_norm_sq hU (0, 1))).mono_left
      (nhdsWithin_mono _ hsub)).eventually (gt_mem_nhds hneg')
    have hI : ∀ᶠ s in 𝓝[<] (0 : ℝ), s ∈ Ioo (-1 : ℝ) 0 := Ioo_mem_nhdsLT (by norm_num)
    obtain ⟨s, hs, hs1⟩ := (hev.and hI).exists
    have hlt : ‖Φ (x, 1 + s)‖ < 1 :=
      h.norm_lt x hx (1 + s) ⟨by linarith [hs1.1], by linarith [hs1.2]⟩
    have hsq : ‖Φ (x, 1 + s)‖ ^ 2 < 1 := by nlinarith [norm_nonneg (Φ (x, 1 + s))]
    rw [slope_def_field] at hs
    simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, Prod.mk_add_mk, add_zero, h1] at hs
    have : 0 < (‖Φ (x, 1 + s)‖ ^ 2 - 1 ^ 2) / (s - 0) :=
      div_pos_of_neg_of_neg (by linarith) (by linarith [hs1.2])
    linarith
  refine lt_of_le_of_ne hge fun h0 => ?_
  obtain ⟨w, hw⟩ := (h.bijective _ hmem).2 (Φ (x, 1))
  have := h.inner_fderiv hU w
  rw [hw, real_inner_self_eq_norm_sq, h1, ← h0] at this
  norm_num at this

/-- Near the compact set the height tells the sides of the sphere. -/
theorem eventually_sign (h : IsCollarChart Q U Φ) :
    ∀ᶠ q in 𝓝ˢ (Q ×ˢ Icc (0 : ℝ) 1), (‖Φ q‖ < 1 ↔ q.2 < 1) ∧ (‖Φ q‖ = 1 ↔ q.2 = 1) := by
  rw [eventually_nhdsSet_iff_forall]
  rintro ⟨x, t⟩ hq
  have hU := h.subset hq
  rcases hq.2.2.lt_or_eq with ht | ht
  · have h1 : ∀ᶠ q in 𝓝 (x, t), ‖Φ q‖ < 1 :=
      (h.contDiffAt hU).continuousAt.norm.eventually (gt_mem_nhds (h.norm_lt x hq.1 t ⟨hq.2.1, ht⟩))
    have h2 : ∀ᶠ q : R3 × ℝ in 𝓝 (x, t), q.2 < 1 :=
      continuous_snd.continuousAt.eventually (gt_mem_nhds ht)
    filter_upwards [h1, h2] with q hq1 hq2
    exact ⟨⟨fun _ => hq2, fun _ => hq1⟩, ⟨fun e => absurd e hq1.ne, fun e => absurd e hq2.ne⟩⟩
  · simp only at ht
    subst ht
    have hc : ContinuousAt (fun q : R3 × ℝ => ⟪Φ q, fderiv ℝ Φ q (0, 1)⟫_ℝ) (x, 1) :=
      (h.contDiffAt hU).continuousAt.inner
        (((h.contDiffAt hU).continuousAt_fderiv (by simp)).clm_apply continuousAt_const)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1
      (inter_mem (h.isOpen.mem_nhds hU) (hc.eventually_const_lt (h.inner_pos hq.1)))
    filter_upwards [Metric.ball_mem_nhds (x, (1 : ℝ)) hr] with q hqr
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hqr
    have hS : ∀ s ∈ Ioo (1 - r) (1 + r), (q.1, s) ∈ U ∧
        0 < ⟪Φ (q.1, s), fderiv ℝ Φ (q.1, s) (0, 1)⟫_ℝ := fun s hs => hsub (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hqr.1, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]⟩)
    have hder : ∀ s ∈ Ioo (1 - r) (1 + r), HasDerivAt (fun s => ‖Φ (q.1, s)‖ ^ 2)
        (2 * ⟪Φ (q.1, s), fderiv ℝ Φ (q.1, s) (0, 1)⟫_ℝ) s := fun s hs => by
      have hl : HasDerivAt (fun s : ℝ => (q.1, s)) ((0 : R3), (1 : ℝ)) s :=
        (hasDerivAt_const s q.1).prodMk (hasDerivAt_id s)
      exact ((h.differentiableAt (hS s hs).1).hasFDerivAt.comp_hasDerivAt s hl).norm_sq
    have hmono : StrictMonoOn (fun s => ‖Φ (q.1, s)‖ ^ 2) (Ioo (1 - r) (1 + r)) :=
      strictMonoOn_of_deriv_pos (convex_Ioo _ _)
        (fun s hs => (hder s hs).continuousAt.continuousWithinAt) fun s hs => by
          rw [interior_Ioo] at hs
          rw [(hder s hs).deriv]
          linarith [(hS s hs).2]
    have h1m : (1 : ℝ) ∈ Ioo (1 - r) (1 + r) := ⟨by linarith, by linarith⟩
    have hqm : q.2 ∈ Ioo (1 - r) (1 + r) := by
      have := hqr.2
      rw [Real.dist_eq, abs_lt] at this
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have htop : ‖Φ (q.1, 1)‖ = 1 := h.norm_top _ (hS 1 h1m).1
    have hsq : ∀ a : ℝ, 0 ≤ a → (a < 1 ↔ a ^ 2 < 1 ^ 2) := fun a ha =>
      (pow_lt_pow_iff_left₀ ha zero_le_one two_ne_zero).symm
    have hsq' : ∀ a : ℝ, 0 ≤ a → (a = 1 ↔ a ^ 2 = 1 ^ 2) := fun a ha =>
      (pow_left_inj₀ ha zero_le_one two_ne_zero).symm
    have e := hmono.lt_iff_lt hqm h1m
    have e' := hmono.eq_iff_eq hqm h1m
    simp only [htop] at e e'
    exact ⟨by rw [hsq _ (norm_nonneg _)]; exact e, by rw [hsq' _ (norm_nonneg _)]; exact e'⟩

end IsCollarChart

/-- A neighbourhood of the compact set that is a product with an interval. -/
theorem exists_product_nhds {Q : Set R3} (hQ : IsCompact Q) {V : Set (R3 × ℝ)}
    (hV : V ∈ 𝓝ˢ (Q ×ˢ Icc (0 : ℝ) 1)) :
    ∃ (P : Set R3) (δ : ℝ), IsOpen P ∧ Q ⊆ P ∧ 0 < δ ∧ P ×ˢ Ioo (-δ) (1 + δ) ⊆ V := by
  obtain ⟨V', hV', hQV', hV'V⟩ := mem_nhdsSet_iff_exists.1 hV
  obtain ⟨P, J, hP, hJ, hQP, hIJ, hsub⟩ :=
    generalized_tube_lemma hQ (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hV' hQV'
  obtain ⟨δ, hδ, hth⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_thickening_subset_open hJ hIJ
  refine ⟨P, δ, hP, hQP, hδ, fun q hq => hV'V (hsub ⟨hq.1, hth ?_⟩)⟩
  rw [Metric.mem_thickening_iff]
  have h1 := hq.2.1
  have h2 := hq.2.2
  refine ⟨max 0 (min q.2 1), ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  rcases le_total q.2 0 with h | h
  · rw [min_eq_left (h.trans zero_le_one), max_eq_left h]
    constructor <;> linarith
  · rcases le_total q.2 1 with h' | h'
    · rw [min_eq_left h', max_eq_right h]
      constructor <;> linarith
    · rw [min_eq_right h', max_eq_right zero_le_one]
      constructor <;> linarith

namespace IsCollarChart

variable {Q : Set R3} {U U' : Set (R3 × ℝ)} {Φ Ψ : R3 × ℝ → R4}

/-- A chart is pushed towards its top by a family that fixes the sphere. -/
theorem exists_supportedFamily_shrink (h : IsCollarChart Q U Φ) {c : ℝ} (hc : 0 < c)
    (hc1 : c ≤ 1) :
    ∃ Θ : ℝ → R4 → R4, Manifold.IsSupportedFamily univ Θ ∧ (∀ t x, ‖x‖ = 1 → Θ t x = x) ∧
      ∀ᶠ q in 𝓝ˢ (Q ×ˢ Icc (0 : ℝ) 1), Θ 1 (Φ q) = Φ (q.1, 1 - c * (1 - q.2)) := by
  obtain ⟨e, hKe, heU, hee, hes, heb⟩ := h.exists_openPartialHomeomorph
  obtain ⟨P, δ, hP, hQP, hδ, hPV⟩ := exists_product_nhds h.isCompact
    (inter_mem (e.open_source.mem_nhdsSet.2 hKe) h.eventually_sign)
  set U₀ : Set (R3 × ℝ) := P ×ˢ Ioo (-δ) (1 + δ) with hU₀
  have hU₀o : IsOpen U₀ := hP.prod isOpen_Ioo
  have hU₀e : U₀ ⊆ e.source := fun q hq => (hPV hq).1
  have hsign : ∀ q ∈ U₀, ‖Φ q‖ = 1 → q.2 = 1 := fun q hq => (hPV hq).2.2.1
  have hKU₀ : Q ×ˢ Icc (0 : ℝ) 1 ⊆ U₀ := prod_mono hQP fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the motion in the coordinates
  set a : ℝ → ℝ := fun s => 1 - Real.smoothTransition s * (1 - c) with ha
  have ha0 : ∀ s, 0 < a s := fun s => by
    have := Real.smoothTransition.le_one s
    have := Real.smoothTransition.nonneg s
    simp only [a]
    nlinarith
  have ha1 : ∀ s, a s ≤ 1 := fun s => by
    have := Real.smoothTransition.nonneg s
    simp only [a]
    nlinarith
  have has : ContDiff ℝ ∞ a :=
    contDiff_const.sub (Real.smoothTransition.contDiff.mul contDiff_const)
  set l : ℝ → R3 × ℝ → R3 × ℝ := fun s q => (q.1, 1 - a s * (1 - q.2)) with hl
  have hls : ContDiff ℝ ∞ fun p : ℝ × (R3 × ℝ) => l p.1 p.2 :=
    (contDiff_fst.comp contDiff_snd).prodMk (contDiff_const.sub ((has.comp contDiff_fst).mul
      (contDiff_const.sub (contDiff_snd.comp contDiff_snd))))
  have hlU₀ : ∀ s, ∀ q ∈ U₀, l s q ∈ U₀ := fun s q hq => by
    refine ⟨hq.1, ?_⟩
    have h1 := hq.2.1
    have h2 := hq.2.2
    have h3 := ha0 s
    have h4 := ha1 s
    simp only [l]
    constructor <;> nlinarith
  have hlK : ∀ s, ∀ q ∈ Q ×ˢ Icc (0 : ℝ) 1, l s q ∈ Q ×ˢ Icc (0 : ℝ) 1 := fun s q hq => by
    refine ⟨hq.1, ?_⟩
    have h1 := hq.2.1
    have h2 := hq.2.2
    have h3 := ha0 s
    have h4 := ha1 s
    simp only [l, mem_Icc]
    constructor <;> nlinarith
  have hlinj : ∀ s, Injective (l s) := fun s q q' e => by
    simp only [l, Prod.mk.injEq] at e
    refine Prod.ext e.1 ?_
    have := mul_left_cancel₀ (ha0 s).ne' (show a s * (1 - q.2) = a s * (1 - q'.2) by linarith [e.2])
    linarith
  have hld : ∀ s q, Bijective (fderiv ℝ (l s) q) := fun s q => by
    have hd : HasFDerivAt (l s) ((ContinuousLinearMap.fst ℝ R3 ℝ).prod
        (a s • ContinuousLinearMap.snd ℝ R3 ℝ)) q := by
      refine hasFDerivAt_fst.prodMk ?_
      have := ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_sub 1).const_mul (a s) |>.const_sub 1
      simpa using this
    rw [hd.fderiv]
    refine ⟨fun v w e => ?_, fun v => ⟨(v.1, (a s)⁻¹ * v.2), ?_⟩⟩
    · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.mk.injEq] at e
      exact Prod.ext e.1 (mul_left_cancel₀ (ha0 s).ne' e.2)
    · ext <;> simp [(ha0 s).ne']
  -- the motion in space
  set W : Set R4 := e '' U₀ with hW
  have hWo : IsOpen W := e.isOpen_image_of_subset_source hU₀o hU₀e
  have hWt : W ⊆ e.target := by
    rintro _ ⟨q, hq, rfl⟩
    exact e.map_source (hU₀e hq)
  have hsymm : ∀ q ∈ U₀, e.symm (Φ q) = q := fun q hq => by
    rw [← hee]
    exact e.left_inv (hU₀e hq)
  set f : ℝ → R4 → R4 := fun s y => Φ (l s (e.symm y)) with hf
  have hfΦ : ∀ s, ∀ q ∈ U₀, f s (Φ q) = Φ (l s q) := fun s q hq => by simp only [f, hsymm q hq]
  have hfs : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W) := by
    refine h.contDiffOn.comp (hls.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk
      (hes.comp contDiff_snd.contDiffOn fun p hp => hWt hp.2))) ?_
    rintro ⟨s, y⟩ ⟨-, q, hq, rfl⟩
    simp only [hee, hsymm q hq]
    exact heU (hU₀e (hlU₀ s q hq))
  obtain ⟨Θ, τ, hΘ, -, -, hΘf, -, -, hτ1, -, hag⟩ :=
    Manifold.exists_supportedFamily_extending_fixing (f := f) (K := Φ '' (Q ×ˢ Icc (0 : ℝ) 1))
      (h.isCompact_prod.image_of_continuousOn (h.contDiffOn.continuousOn.mono h.subset)) hWo
      (by rintro _ ⟨q, hq, rfl⟩; exact ⟨q, hKU₀ hq, congrFun hee q⟩) hfs
      (by
        rintro _ ⟨q, hq, rfl⟩
        rw [hee, hfΦ 0 q hq]
        simp [l, a])
      isOpen_univ (V := ∅) isOpen_empty (fun _ y hy => absurd hy.1 (notMem_empty y))
      (by
        rintro s - _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ e'
        rw [hfΦ s q (hKU₀ hq), hfΦ s q' (hKU₀ hq')] at e'
        rw [hlinj s (h.injOn (hlK s q hq) (hlK s q' hq') e')])
      (by
        rintro s - _ ⟨q, hq, rfl⟩
        have hqU := hKU₀ hq
        have hd1 : HasFDerivAt (f s) (fderiv ℝ (f s) (Φ q)) (Φ q) := by
          refine (ContDiffAt.differentiableAt (n := ∞) ?_ (by simp)).hasFDerivAt
          exact (hfs.comp (contDiff_const.prodMk contDiff_id).contDiffOn
            (fun y hy => ⟨mem_univ s, hy⟩)).contDiffAt (hWo.mem_nhds ⟨q, hqU, congrFun hee q⟩)
        have hd2 := hd1.comp q (h.differentiableAt (heU (hU₀e hqU))).hasFDerivAt
        have hd3 : HasFDerivAt (fun q => Φ (l s q))
            ((fderiv ℝ Φ (l s q)).comp (fderiv ℝ (l s) q)) q :=
          (h.differentiableAt (heU (hU₀e (hlU₀ s q hqU)))).hasFDerivAt.comp q
            ((hls.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) q).hasFDerivAt
        have e1 := hd2.unique (hd3.congr_of_eventuallyEq
          (by filter_upwards [hU₀o.mem_nhds hqU] with p hp using hfΦ s p hp))
        have hb : Bijective ((fderiv ℝ (f s) (Φ q)) ∘ (fderiv ℝ Φ q)) := by
          have : ⇑((fderiv ℝ (f s) (Φ q)).comp (fderiv ℝ Φ q)) =
              fderiv ℝ (f s) (Φ q) ∘ fderiv ℝ Φ q := rfl
          rw [← this, e1]
          exact (heb _ (hU₀e (hlU₀ s q hqU))).comp (hld s q)
        exact (Bijective.of_comp_iff _ (heb q (hU₀e hqU))).1 hb)
      (fun _ _ _ _ => Or.inl (mem_univ _)) (A₀ := sphere 0 1) isClosed_sphere
      (by
        rintro s - _ ⟨hy, q, hq, rfl⟩
        rw [hee] at hy ⊢
        rw [hfΦ s q hq]
        have := hsign q hq (mem_sphere_zero_iff_norm.1 hy)
        simp only [l, this, sub_self, mul_zero, sub_zero]
        rw [← this])
      (by
        rintro s - _ ⟨q, hq, rfl⟩ hy
        have hqU := hKU₀ hq
        rw [hfΦ s q hqU, mem_sphere_zero_iff_norm] at hy
        have h1 := hsign _ (hlU₀ s q hqU) hy
        simp only [l] at h1
        have h2 : q.2 = 1 := by
          have := (mul_eq_zero.1 (show a s * (1 - q.2) = 0 by linarith)).resolve_left (ha0 s).ne'
          linarith
        rw [mem_sphere_zero_iff_norm, ← Prod.mk.eta (p := q), h2]
        exact h.norm_top _ (h.subset ⟨hq.1, by simp⟩))
  refine ⟨Θ, hΘ, fun t x hx => hΘf t x (mem_sphere_zero_iff_norm.2 hx), ?_⟩
  have h1 : ∀ᶠ q in 𝓝ˢ (Q ×ˢ Icc (0 : ℝ) 1), ∀ t, Θ t (Φ q) = f (τ t) (Φ q) := by
    rw [eventually_nhdsSet_iff_forall] at hag ⊢
    exact fun q hq => (h.contDiffAt (h.subset hq)).continuousAt.eventually (hag _ ⟨q, hq, rfl⟩)
  filter_upwards [h1, hU₀o.mem_nhdsSet.2 hKU₀] with q hq hqU
  rw [hq 1, hτ1, hfΦ 1 q hqU]
  simp [l, a]

/-- **Charts with the same top differ by a diffeomorphism that fixes the sphere.** -/
theorem exists_supportedFamily (h : IsCollarChart Q U Φ) (h' : IsCollarChart Q U' Ψ)
    (htop : ∀ᶠ x in 𝓝ˢ Q, Φ (x, 1) = Ψ (x, 1)) :
    ∃ Θ : ℝ → R4 → R4, Manifold.IsSupportedFamily univ Θ ∧ (∀ t x, ‖x‖ = 1 → Θ t x = x) ∧
      ∀ᶠ q in 𝓝ˢ (Q ×ˢ Icc (0 : ℝ) 1), Θ 1 (Φ q) = Ψ q := by
  obtain ⟨e, hKe, heU, hee, hes, heb⟩ := h.exists_openPartialHomeomorph
  have htop' : ∀ᶠ q : R3 × ℝ in 𝓝ˢ (Q ×ˢ Icc (0 : ℝ) 1), Φ (q.1, 1) = Ψ (q.1, 1) := by
    rw [eventually_nhdsSet_iff_forall] at htop ⊢
    exact fun q hq => continuous_fst.continuousAt.eventually (htop q.1 hq.1)
  obtain ⟨P, δ, hP, hQP, hδ, hPV⟩ := exists_product_nhds h.isCompact (inter_mem (inter_mem
    (inter_mem (e.open_source.mem_nhdsSet.2 hKe) h.eventually_sign)
    (inter_mem (h'.isOpen.mem_nhdsSet.2 h'.subset) h'.eventually_sign)) htop')
  set U₀ : Set (R3 × ℝ) := P ×ˢ Ioo (-δ) (1 + δ) with hU₀
  have hU₀o : IsOpen U₀ := hP.prod isOpen_Ioo
  have hU₀e : U₀ ⊆ e.source := fun q hq => (hPV hq).1.1.1
  have hKU₀ : Q ×ˢ Icc (0 : ℝ) 1 ⊆ U₀ := prod_mono hQP fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set W : Set R4 := e '' U₀ with hW
  have hWo : IsOpen W := e.isOpen_image_of_subset_source hU₀o hU₀e
  have hsymm : ∀ q ∈ U₀, e.symm (Φ q) = q := fun q hq => by
    rw [← hee]
    exact e.left_inv (hU₀e hq)
  -- the germ at the top
  set g : R4 → R4 := fun y => Ψ (e.symm y) with hg
  have hgΦ : ∀ q ∈ U₀, g (Φ q) = Ψ q := fun q hq => by simp only [g, hsymm q hq]
  have hgs : ContDiffOn ℝ ∞ g W := by
    refine h'.contDiffOn.comp (hes.mono ?_) ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact e.map_source (hU₀e hq)
    · rintro _ ⟨q, hq, rfl⟩
      rw [hee, hsymm q hq]
      exact (hPV hq).1.2.1
  have hgfix : ∀ y ∈ W, ‖y‖ = 1 → g y = y := by
    rintro _ ⟨q, hq, rfl⟩ hy
    rw [hee] at hy ⊢
    rw [hgΦ q hq]
    have h1 : q.2 = 1 := (hPV hq).1.1.2.2.1 hy
    have h2 : q = (q.1, 1) := Prod.ext rfl h1
    have h3 : Φ (q.1, 1) = Ψ (q.1, 1) := (hPV hq).2
    rw [h2, h3]
  have hmem1 : ∀ x ∈ Q, (x, (1 : ℝ)) ∈ U₀ := fun x hx => hKU₀ ⟨hx, by simp⟩
  have hC : IsCompact ((fun x => Φ (x, 1)) '' Q) := h.isCompact.image_of_continuousOn
    (h.contDiffOn.continuousOn.comp (by fun_prop) fun x hx => heU (hU₀e (hmem1 x hx)))
  have hgd : ∀ q ∈ U₀, HasFDerivAt g (fderiv ℝ g (Φ q)) (Φ q) := fun q hq =>
    ((hgs.contDiffAt (hWo.mem_nhds ⟨q, hq, congrFun hee q⟩)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨Θ₂, hΘ₂, hfix₂, hag₂⟩ := exists_supportedFamily_extending_sphereGerm (O := univ) hC hWo
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hmem1 x hx, congrFun hee _⟩)
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact mem_sphere_zero_iff_norm.2 (h.norm_top x (heU (hU₀e (hmem1 x hx))))) hgs hgfix
    (by
      rintro _ ⟨x, hx, rfl⟩
      have hq := hmem1 x hx
      have hU := heU (hU₀e hq)
      have hn : ‖Φ (x, 1)‖ = 1 := h.norm_top x hU
      have hΨΦ : Φ (x, 1) = Ψ (x, 1) := (hPV hq).2
      obtain ⟨w, hw⟩ := (heb _ (hU₀e hq)).2 (Φ (x, 1))
      have hw2 : 0 < w.2 := by
        have h1 := h.inner_fderiv hU w
        rw [hw, real_inner_self_eq_norm_sq, hn] at h1
        have h2 := h.inner_pos hx
        by_contra hle
        nlinarith
      have hchain : fderiv ℝ g (Φ (x, 1)) (Φ (x, 1)) = fderiv ℝ Ψ (x, 1) w := by
        have h1 := (hgd _ hq).comp (x, (1 : ℝ)) (h.differentiableAt hU).hasFDerivAt
        have h2 := h1.unique ((h'.differentiableAt (hPV hq).1.2.1).hasFDerivAt.congr_of_eventuallyEq
          (by filter_upwards [hU₀o.mem_nhds hq] with p hp using hgΦ p hp))
        have h3 := DFunLike.congr_fun h2 w
        rw [← h3, ContinuousLinearMap.comp_apply, hw]
      show 0 < ⟪Φ (x, 1), fderiv ℝ g (Φ (x, 1)) (Φ (x, 1))⟫_ℝ
      rw [hchain, hΨΦ, h'.inner_fderiv (hPV hq).1.2.1]
      exact mul_pos hw2 (h'.inner_pos hx))
    isOpen_univ (subset_univ _)
  -- the germ fills a collar
  have hV₂ : ∀ᶠ q in 𝓝ˢ (Q ×ˢ {(1 : ℝ)}), Θ₂ 1 (Φ q) = Ψ q := by
    rw [eventually_nhdsSet_iff_forall] at hag₂ ⊢
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain rfl : t = 1 := ht
    filter_upwards [(h.contDiffAt (heU (hU₀e (hmem1 x hx)))).continuousAt.eventually
      (hag₂ _ ⟨x, hx, rfl⟩), hU₀o.mem_nhds (hmem1 x hx)] with q hq hqU
    rw [hq, hgΦ q hqU]
  obtain ⟨V₂, hV₂o, hQV₂, hV₂'⟩ := mem_nhdsSet_iff_exists.1 hV₂
  obtain ⟨P', J, hP', hJ, hQP', h1J, hsub⟩ :=
    generalized_tube_lemma h.isCompact (isCompact_singleton (x := (1 : ℝ))) hV₂o hQV₂
  obtain ⟨r, hr, hrJ⟩ := Metric.isOpen_iff.1 hJ 1 (h1J rfl)
  set c : ℝ := min 1 (r / 2) with hc
  have hc0 : 0 < c := lt_min one_pos (by linarith)
  have hcr : c ≤ r / 2 := min_le_right _ _
  obtain ⟨Θ₁, hΘ₁, hfix₁, hag₁⟩ := h.exists_supportedFamily_shrink hc0 (min_le_left _ _)
  obtain ⟨Θ₃, hΘ₃, hfix₃, hag₃⟩ := h'.exists_supportedFamily_shrink hc0 (min_le_left _ _)
  obtain ⟨Θ₃', hΘ₃', hinv⟩ := hΘ₃.exists_inverse
  refine ⟨_, hΘ₃'.comp (hΘ₂.comp hΘ₁), fun t x hx => ?_, ?_⟩
  · have : Θ₃' t x = x := by
      have := (hinv t x).1
      rwa [hfix₃ t x hx] at this
    simp only [hfix₁ t x hx, hfix₂ t x hx, this]
  · have hnear : ∀ᶠ q : R3 × ℝ in 𝓝ˢ (Q ×ˢ Icc (0 : ℝ) 1), q ∈ P' ×ˢ Ioo (-1 : ℝ) 2 :=
      (hP'.prod isOpen_Ioo).mem_nhdsSet.2 (prod_mono hQP' fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    filter_upwards [hag₁, hag₃, hnear] with q h1 h3 hq
    have hmem : (q.1, 1 - c * (1 - q.2)) ∈ V₂ := hsub ⟨hq.1, hrJ (by
      have h4 := hq.2.1
      have h5 := hq.2.2
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> nlinarith)⟩
    have h2 : Θ₂ 1 (Φ (q.1, 1 - c * (1 - q.2))) = Ψ (q.1, 1 - c * (1 - q.2)) := hV₂' hmem
    simp only [h1, h2, ← h3, (hinv 1 _).1]

end IsCollarChart

end FurtherTheory.TreeChart

end
