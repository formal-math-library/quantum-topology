/-
Maps to the circle that are dual to the middle of a collar.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Regluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SameClass
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Canon.Manifold.Period
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Maps dual to the middle of a collar

The middle of a collar is the fibre of a map to the circle that is constant off the collar, and any
two maps dual to the middle are homotopic.

## Main results

* `InstantonKnot.IsDual.sameClassOn`: uniqueness up to homotopy.
* `InstantonKnot.exists_isDual`: existence, for smooth collars.
-/

open scoped Manifold ContDiff
open Set Filter Topology
open FurtherProofs.PropertyP (IsCircleMap neg_mem_slitPlane)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Near a point of the middle the map is above the axis after it and below before it. -/
theorem IsDual.eventually_im {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y]
    {u : S × ℝ → Y} (hu : IsOpenEmbedding u) {θ : Y → ℂ} (h : IsDual θ u) (p : S) :
    ∀ᶠ x in 𝓝 (p, (0 : ℝ)), (0 < x.2 → 0 < (θ (u x)).im) ∧ (x.2 < 0 → (θ (u x)).im < 0) := by
  have hc : Continuous fun x => θ (u x) := h.continuous.comp hu.continuous
  have h0 : ∀ᶠ x in 𝓝 p ×ˢ 𝓝 (0 : ℝ), 0 < (θ (u x)).re := by
    rw [← nhds_prod_eq]
    refine continuousAt_const.eventually_lt (Complex.continuous_re.comp hc).continuousAt ?_
    simp [(h.eq_one_iff (u (p, 0))).2 ⟨p, rfl⟩]
  obtain ⟨V, hV, W, hW, hVW⟩ := eventually_prod_iff.1 h0
  obtain ⟨ε, hε, hεW⟩ := Metric.eventually_nhds_iff.1 hW
  have him (q) : Continuous fun t => (θ (u (q, t))).im :=
    Complex.continuous_im.comp (hc.comp (.prodMk_right q))
  -- the imaginary part does not vanish off the middle
  have h1 (q) (hq : V q) (t : ℝ) (ht : |t| < ε) (h1 : (θ (u (q, t))).im = 0) : t = 0 := by
    have hre : (θ (u (q, t))).re = 1 := by
      have := Complex.sq_norm_sub_sq_im (θ (u (q, t)))
      rw [h.norm_eq_one, h1] at this
      nlinarith [hVW hq (hεW (y := t) (by simpa using ht))]
    obtain ⟨q', hq'⟩ := (h.eq_one_iff _).1 (Complex.ext hre h1)
    exact (congrArg Prod.snd (hu.injective hq')).symm
  rw [nhds_prod_eq]
  refine eventually_prod_iff.2 ⟨V, hV, fun t => |t| < ε, Metric.eventually_nhds_iff.2
    ⟨ε, hε, fun t ht => by simpa using ht⟩, fun {q} hq {t} ht => ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
  · obtain ⟨t', ht', ht0⟩ := ((h.im_pos q).and (Ioo_mem_nhdsGT hε)).exists
    by_contra! hneg
    obtain ⟨t₁, ht₁, h2⟩ := isPreconnected_Ioo.intermediate_value ⟨h0, (abs_lt.1 ht).2⟩ ht0
      (him q).continuousOn ⟨hneg, ht'.le⟩
    exact ht₁.1.ne' (h1 q hq t₁ (abs_lt.2 ⟨by linarith [ht₁.1], ht₁.2⟩) h2)
  · obtain ⟨t', ht', ht0⟩ := ((h.im_neg q).and (Ioo_mem_nhdsLT (neg_lt_zero.2 hε))).exists
    by_contra! hneg
    obtain ⟨t₁, ht₁, h2⟩ := isPreconnected_Ioo.intermediate_value ht0 ⟨(abs_lt.1 ht).1, h0⟩
      (him q).continuousOn ⟨ht'.le, hneg⟩
    exact ht₁.2.ne (h1 q hq t₁ (abs_lt.2 ⟨ht₁.1, by linarith [ht₁.2]⟩) h2)

/-- Two maps dual to the middle of one collar are homotopic. -/
theorem IsDual.sameClassOn {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y] {u : S × ℝ → Y}
    (hu : IsOpenEmbedding u) {θ η : Y → ℂ} (h : IsDual θ u) (h' : IsDual η u) :
    SameClassOn univ θ η := by
  have hexp {z : ℂ} (hz : ‖z‖ = 1) : Complex.exp (Complex.arg (-z) * Complex.I) = -z := by
    have := Complex.norm_mul_exp_arg_mul_I (-z)
    rwa [norm_neg, hz, Complex.ofReal_one, one_mul] at this
  refine ⟨fun y => Complex.arg (-η y) - Complex.arg (-θ y),
    (continuous_iff_continuousAt.2 fun y => ?_).continuousOn, fun y _ => ?_⟩
  · by_cases hy : θ y = 1
    · obtain ⟨p, rfl⟩ := (h.eq_one_iff y).1 hy
      have hy' : η (u (p, 0)) = 1 := (h'.eq_one_iff _).2 ⟨p, rfl⟩
      have hc {ζ : Y → ℂ} (hζ : Continuous ζ) (h1 : ζ (u (p, 0)) = 1) :
          ContinuousAt (fun y => Complex.arg (ζ y)) (u (p, 0)) :=
        ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (by simp [h1]))
          hζ.continuousAt
      refine ((hc h'.continuous hy').sub (hc h.continuous hy)).congr ?_
      rw [← hu.map_nhds_eq, EventuallyEq, eventually_map]
      filter_upwards [h.eventually_im hu p, h'.eventually_im hu p] with ⟨q, t⟩ ht ht'
      rw [Pi.sub_apply]
      rcases lt_trichotomy t 0 with h0 | rfl | h0
      · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (ht.2 h0),
          Complex.arg_neg_eq_arg_add_pi_of_im_neg (ht'.2 h0)]
        ring
      · rw [(h.eq_one_iff _).2 ⟨q, rfl⟩, (h'.eq_one_iff _).2 ⟨q, rfl⟩]
        ring
      · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (ht.1 h0),
          Complex.arg_neg_eq_arg_sub_pi_of_im_pos (ht'.1 h0)]
        ring
    · have hy' : η y ≠ 1 := fun h1 => hy ((h.eq_one_iff y).2 ((h'.eq_one_iff y).1 h1))
      have hc {ζ : Y → ℂ} (hζ : IsDual ζ u) (h1 : ζ y ≠ 1) :
          ContinuousAt (fun y => Complex.arg (-ζ y)) y :=
        ContinuousAt.comp (g := Complex.arg) (f := fun y => -ζ y)
          (Complex.continuousAt_arg (neg_mem_slitPlane (hζ.norm_eq_one y) h1))
          hζ.continuous.neg.continuousAt
      exact (hc h' hy').sub (hc h hy)
  · have h0 : θ y ≠ 0 := norm_ne_zero_iff.1 (by rw [h.norm_eq_one]; exact one_ne_zero)
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hexp (h'.norm_eq_one y),
      hexp (h.norm_eq_one y), neg_div_neg_eq, mul_div_cancel₀ _ h0]

/-- A smooth odd function that is positive after zero, not flat at zero, and constant off an
interval. -/
private theorem exists_step {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ (∀ t, s (-t) = -s t) ∧ (∀ t > 0, 0 < s t ∧ s t ≤ 1 / 2) ∧
      (∀ t, δ / 2 ≤ t → s t = 1 / 2) ∧ HasDerivAt s δ⁻¹ 0 := by
  set τ : ℝ → ℝ := fun t => Real.smoothTransition ((t - δ / 4) / (δ / 4))
  have hτ : ContDiff ℝ ∞ τ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hτ0 (t) (ht : t ≤ δ / 4) : τ t = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hτ1 (t) (ht : δ / 2 ≤ t) : τ t = 1 := Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))
  refine ⟨fun t => t * δ⁻¹ * (1 - τ t) * (1 - τ (-t)) + (τ t - τ (-t)) / 2, ?_, fun t => ?_,
    fun t ht => ?_, fun t ht => ?_, ?_⟩
  · have := hτ.comp (contDiff_neg (𝕜 := ℝ) (F := ℝ))
    exact (((contDiff_id.mul contDiff_const).mul (contDiff_const.sub hτ)).mul
      (contDiff_const.sub this)).add ((hτ.sub this).div_const 2)
  · beta_reduce
    rw [neg_neg]
    ring
  · beta_reduce
    rw [hτ0 (-t) (by linarith), sub_zero, sub_zero, mul_one]
    have h0 : 0 ≤ τ t := Real.smoothTransition.nonneg _
    have h1 : τ t ≤ 1 := Real.smoothTransition.le_one _
    have h2 : 0 < t * δ⁻¹ := by positivity
    rcases h1.eq_or_lt with h | h
    · rw [h]
      norm_num
    · have h3 : t * δ⁻¹ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hδ]
        by_contra! h4
        exact h.ne (hτ1 t (by linarith))
      constructor
      · nlinarith
      · nlinarith
  · simp [hτ1 t ht, hτ0 (-t) (by linarith)]
  · have h := (hasDerivAt_id (0 : ℝ)).mul_const δ⁻¹
    rw [one_mul] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show -(δ / 4) < 0 by linarith) (show 0 < δ / 4 by linarith)]
      with t ht
    simp [hτ0 t ht.2.le, hτ0 (-t) (by linarith [ht.1])]

/-- The middle of a smooth collar is the regular fibre of a smooth map to the circle, which is
constant off a thin part of the collar. -/
theorem exists_isDual {S Y : Type} [TopologicalSpace S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {u : S × ℝ → Y} (hu : IsOpenEmbedding u)
    (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ : Y → ℂ, IsDual θ u ∧ IsCircleMap θ ∧
      (∀ y, θ y = 1 → Manifold.angularForm (𝓡 3) θ y ≠ 0) ∧
        ∀ y ∉ u '' (univ ×ˢ Ioo (-δ) δ), θ y = -1 := by
  obtain ⟨s, hsc, hsn, hs0, hs1, hsd⟩ := exists_step hδ
  have hz : s 0 = 0 := by
    have := hsn 0
    rw [neg_zero] at this
    linarith
  set G : ℝ → ℂ := fun t => Complex.exp ((2 * Real.pi * s t : ℝ) * Complex.I)
  have hG : ContDiff ℝ ∞ G :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hsc)).mul contDiff_const).cexp
  have hG0 : HasDerivAt G ((2 * Real.pi * δ⁻¹ : ℝ) * Complex.I) 0 := by
    have := ((hsd.const_mul (2 * Real.pi)).ofReal_comp.mul_const Complex.I).cexp
    simpa [G, hz] using this
  have hG1 (t) (ht : G t = 1) : t = 0 := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 ht
    have hn : s t = n := by
      have := congrArg Complex.im hn
      simp only [Complex.im_ofReal_mul, Complex.I_im, mul_one] at this
      have h2 : ((n : ℂ) * (2 * Real.pi * Complex.I)).im = 2 * Real.pi * n := by
        simp [mul_comm]
      exact mul_left_cancel₀ Real.two_pi_pos.ne' (this.trans h2)
    have hpos (t) (ht : 0 < t) (n : ℤ) : s t ≠ n := fun h => by
      have := hs0 t ht
      rw [h] at this
      have h3 : 0 < n := by exact_mod_cast this.1
      have h4 : (n : ℝ) < 1 := this.2.trans_lt (by norm_num)
      have h5 : n < 1 := by exact_mod_cast h4
      omega
    rcases lt_trichotomy t 0 with h | h | h
    · exact (hpos (-t) (neg_pos.2 h) (-n) (by rw [hsn, hn, Int.cast_neg])).elim
    · exact h
    · exact (hpos t h n hn).elim
  have hGδ (t) (ht : δ / 2 ≤ |t|) : G t = -1 := by
    rcases le_abs'.1 ht with h | h
    · have := hsn (-t)
      rw [neg_neg, hs1 (-t) (by linarith)] at this
      simp only [G, this]
      rw [show (2 * Real.pi * -(1 / 2) : ℝ) = -Real.pi by ring, Complex.ofReal_neg, neg_mul,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
    · simp only [G, hs1 t h]
      rw [show (2 * Real.pi * (1 / 2) : ℝ) = Real.pi by ring, Complex.exp_pi_mul_I]
  set θ : Y → ℂ := Function.extend u (fun x => G x.2) fun _ => -1
  have hθ (x) : θ (u x) = G x.2 := hu.injective.extend_apply _ _ x
  -- the map is constant off the middle part
  have hfar (y) (hy : y ∉ u '' (univ ×ˢ Icc (-(δ / 2)) (δ / 2))) : θ y = -1 := by
    by_cases h : ∃ x, u x = y
    · obtain ⟨x, rfl⟩ := h
      rw [hθ]
      refine hGδ _ (le_of_not_gt fun h => hy ⟨x, ⟨mem_univ _, ?_⟩, rfl⟩)
      exact ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩
    · exact Function.extend_apply' _ _ _ h
  have h1 (y) : θ y = 1 ↔ y ∈ range fun p => u (p, 0) := by
    refine ⟨fun h => ?_, ?_⟩
    · by_cases hy : ∃ x, u x = y
      · obtain ⟨x, rfl⟩ := hy
        rw [hθ] at h
        exact ⟨x.1, congrArg u (Prod.ext rfl (hG1 _ h).symm)⟩
      · rw [show θ y = -1 from Function.extend_apply' _ _ _ hy] at h
        norm_num at h
    · rintro ⟨p, rfl⟩
      rw [hθ]
      simp [G, hz]
  have hcm : IsCircleMap θ := by
    refine ⟨fun y => ?_, fun y => ?_⟩
    · by_cases h : ∃ x, u x = y
      · obtain ⟨x, rfl⟩ := h
        obtain ⟨Φ, hΦ, huΦ⟩ := hs x
        have hx : u x ∈ Φ.target := huΦ hΦ ▸ Φ.map_source hΦ
        have h2 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ fun x : S × ℝ => G x.2 :=
          hG.contMDiff.comp contMDiff_snd
        refine ((h2 _).comp (u x) (Φ.symm.contMDiffOn.contMDiffAt
          (Φ.open_target.mem_nhds hx))).congr_of_eventuallyEq ?_
        filter_upwards [Φ.open_target.mem_nhds hx] with y hy
        have hy' : u (Φ.symm y) = y := (huΦ (Φ.map_target hy)).trans (Φ.right_inv hy)
        rw [Function.comp_apply, ← hθ, hy']
      · refine (contMDiffAt_const (c := (-1 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [((isCompact_univ.prod isCompact_Icc).image
          hu.continuous).isClosed.isOpen_compl.mem_nhds fun h' => h (image_subset_range _ _ h')]
          with y hy using hfar y hy
    · by_cases h : ∃ x, u x = y
      · obtain ⟨x, rfl⟩ := h
        rw [hθ, Complex.norm_exp_ofReal_mul_I]
      · rw [show θ y = -1 from Function.extend_apply' _ _ _ h, norm_neg, norm_one]
  have him (t) (ht : 0 < s t) (ht' : s t < 1 / 2) : 0 < (G t).im := by
    rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hlt : ∀ᶠ t in 𝓝 (0 : ℝ), |s t| < 1 / 2 :=
    hsc.continuous.abs.continuousAt.eventually_lt continuousAt_const (by rw [hz]; norm_num)
  refine ⟨θ, ⟨hcm.contMDiff.continuous, hcm.norm_eq_one, h1, fun p => ?_, fun p => ?_⟩, hcm,
    fun y hy h => ?_,
    fun y hy => hfar y fun h => hy (image_mono (prod_mono_right fun t ht => ?_) h)⟩
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt] with t ht ht'
    rw [hθ]
    exact him t (hs0 t ht).1 (abs_lt.1 ht').2
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt] with t ht ht'
    have h2 := him (-t) (hs0 _ (neg_pos.2 ht)).1 (by rw [hsn]; linarith [(abs_lt.1 ht').1])
    rw [hθ]
    rw [Complex.exp_ofReal_mul_I_im, hsn, mul_neg, Real.sin_neg, neg_pos] at h2
    rwa [Complex.exp_ofReal_mul_I_im]
  · obtain ⟨p, rfl⟩ := (h1 y).1 hy
    have h2 := (hcm.contMDiff.mdifferentiableAt (x := u (p, 0)) (by simp)).hasMFDerivAt
    have h3 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t : ℝ => u (p, t) :=
      hs.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    obtain ⟨D, hD⟩ : ∃ D : ℝ →L[ℝ] ℂ, D = (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ (u (p, 0))).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => u (p, t)) 0) := ⟨_, rfl⟩
    have h4 : HasFDerivAt (θ ∘ fun t => u (p, t)) D (0 : ℝ) :=
      hD ▸ (h2.comp (0 : ℝ) (h3.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
    have h5 : HasFDerivAt G D 0 := h4.congr_of_eventuallyEq (.of_forall fun t => (hθ (p, t)).symm)
    have h6 : (2 * Real.pi)⁻¹ * (starRingEnd ℂ (θ (u (p, 0))) * D 1).im = 0 :=
      hD ▸ DFunLike.congr_fun h fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => u (p, t)) 0 (1 : ℝ)
    rw [hy, map_one, one_mul, h5.hasDerivAt.unique hG0, Complex.im_ofReal_mul, Complex.I_im] at h6
    have := Real.pi_pos
    have : (2 * Real.pi)⁻¹ * (2 * Real.pi * δ⁻¹ * 1) ≠ 0 := by positivity
    exact this h6
  · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

end FurtherProofs.InstantonKnot
