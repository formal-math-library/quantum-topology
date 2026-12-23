/-
Tamed maps of small discs and half discs move little when their energy is small.
-/
import Canon.Lemmas.FloerAnalysis.REG.Removal.Puncture
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The oscillation of a tamed map on a small disc

A map of a small piece of the strip into a vector space that is tamed by a constant alternating
form, and takes the edge into an isotropic subspace, moves by at most a constant times the square
root of its energy on a smaller piece.  About each point some short circle or half circle has
small length, and the movement from it to the centre is bounded by the energy, as the punctured
disc is a tamed half infinite rectangle.  Two centres at distance `D` on a horizontal or vertical
line are compared through a common point of such circles with radii between `3 D / 4` and `D`.

## Main results

* `FloerTheory.BorderedUniqueness.exists_norm_sub_le_of_tamed`: the bound.
-/

open Set Metric MeasureTheory Filter FloerAnalysis
open scoped Topology ENNReal Real

namespace FloerTheory.BorderedUniqueness

/-- The square of the euclidean distance from the puncture in polar coordinates. -/
theorem sq_add_sq_polarMap_sub {z : ℝ × ℝ} {κ θ₀ : ℝ} (p : ℝ × ℝ) :
    ((polarMap z κ θ₀ p).1 - z.1) ^ 2 + ((polarMap z κ θ₀ p).2 - z.2) ^ 2 =
      Real.exp (-κ * p.2) ^ 2 := by
  simp only [polarMap, add_sub_cancel_left]
  linear_combination (Real.exp (-κ * p.2)) ^ 2 * Real.sin_sq_add_cos_sq (κ * p.1 + θ₀)

/-- The coordinates are injective on an open sector of angle at most a full turn. -/
theorem injOn_polarMap {z : ℝ × ℝ} {κ θ₀ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 2 * π) :
    InjOn (polarMap z κ θ₀) (Ioo (0 : ℝ) 1 ×ˢ univ) := by
  intro p hp q hq h
  have he : Real.exp (-κ * p.2) = Real.exp (-κ * q.2) := by
    refine (pow_left_inj₀ (Real.exp_pos _).le (Real.exp_pos _).le two_ne_zero).1 ?_
    rw [← sq_add_sq_polarMap_sub (z := z) (θ₀ := θ₀) p,
      ← sq_add_sq_polarMap_sub (z := z) (θ₀ := θ₀) q, h]
  have h2 : p.2 = q.2 := mul_left_cancel₀ (neg_ne_zero.2 hκ.ne') (Real.exp_injective he)
  simp only [polarMap, Prod.mk.injEq, add_right_inj, he,
    mul_right_inj' (Real.exp_pos _).ne'] at h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj h.1 h.2)
  have hlt : |κ * p.1 + θ₀ - (κ * q.1 + θ₀)| < 2 * π := by
    rw [show κ * p.1 + θ₀ - (κ * q.1 + θ₀) = κ * (p.1 - q.1) by ring, abs_mul, abs_of_pos hκ]
    have : |p.1 - q.1| < 1 :=
      abs_lt.2 ⟨by linarith [hp.1.1, hq.1.2], by linarith [hp.1.2, hq.1.1]⟩
    calc κ * |p.1 - q.1| < κ * 1 := mul_lt_mul_of_pos_left this hκ
      _ ≤ 2 * π := by linarith
  have hk0 : k = 0 := by
    rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
    have : |(k : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [hk0, Int.cast_zero, mul_zero, sub_eq_zero] at hk
  exact Prod.ext (mul_left_cancel₀ hκ.ne' (by linarith)) h2

/-- The Jacobian of the coordinates. -/
theorem det_fderiv_polarMap {z : ℝ × ℝ} {κ θ₀ : ℝ} (p : ℝ × ℝ) :
    (fderiv ℝ (polarMap z κ θ₀) p).det = (κ * Real.exp (-κ * p.2)) ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero,
    Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr, ContinuousLinearMap.coe_coe,
    Matrix.cons_val_zero, Matrix.cons_val_one, fderiv_polarMap_fst, fderiv_polarMap_snd,
    polarVelocity]
  linear_combination (κ * Real.exp (-κ * p.2)) ^ 2 * Real.sin_sq_add_cos_sq (κ * p.1 + θ₀)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : V →L[ℝ] V →L[ℝ] ℝ} {L : Submodule ℝ V} {c η : ℝ} {f : ℝ × ℝ → V} {N : Set (ℝ × ℝ)}

section polar

variable (hΩ : ∀ v, Ω v v = 0) (hΩL : ∀ v ∈ L, ∀ v' ∈ L, Ω v v' = 0) (hc : 0 < c) (hη : 0 ≤ η)
  (hN : UniqueDiffOn ℝ N) (hf : ContDiffOn ℝ 2 f N)
  (htame : ∀ z ∈ N, c * (‖fderivWithin ℝ f N z (1, 0)‖ ^ 2 + ‖fderivWithin ℝ f N z (0, 1)‖ ^ 2) ≤
    Ω (fderivWithin ℝ f N z (1, 0)) (fderivWithin ℝ f N z (0, 1)))
  (hL : ∀ z ∈ N, z.1 = 0 ∨ z.1 = 1 → f z ∈ L)
  (hE : ∫⁻ z in N, ENNReal.ofReal
    (Ω (fderivWithin ℝ f N z (1, 0)) (fderivWithin ℝ f N z (0, 1))) ≤ ENNReal.ofReal η)
  {z : ℝ × ℝ} {κ θ₀ a b : ℝ}

include hΩ hΩL hc hf htame hL in
/-- In polar coordinates about a point, a rectangle of a tamed map is tamed, and its derivatives
are those of the map after those of the coordinates. -/
theorem isTamedRect_comp_polarMap (hab : a < b)
    (hmem : ∀ p ∈ timeRect a b, polarMap z κ θ₀ p ∈ N)
    (hedge : (∀ t, polarMap z κ θ₀ (0, t) = polarMap z κ θ₀ (1, t)) ∨
      ∀ t ∈ Icc a b, ((polarMap z κ θ₀ (0, t)).1 = 0 ∨ (polarMap z κ θ₀ (0, t)).1 = 1) ∧
        ((polarMap z κ θ₀ (1, t)).1 = 0 ∨ (polarMap z κ θ₀ (1, t)).1 = 1)) :
    IsTamedRect Ω (c / 2) a b (f ∘ polarMap z κ θ₀) ∧
      ∀ p ∈ timeRect a b, ∀ d, rectDeriv (f ∘ polarMap z κ θ₀) a b d p =
        fderivWithin ℝ f N (polarMap z κ θ₀ p) (fderiv ℝ (polarMap z κ θ₀) p d) := by
  set Φ := polarMap z κ θ₀
  have hΦd : ∀ p, HasFDerivAt Φ (fderiv ℝ Φ p) p := fun p =>
    ((contDiff_polarMap (n := 1)).differentiable one_ne_zero p).hasFDerivAt
  have hw : ∀ p ∈ timeRect a b, HasFDerivWithinAt (f ∘ Φ)
      ((fderivWithin ℝ f N (Φ p)).comp (fderiv ℝ Φ p)) (timeRect a b) p := fun p hp =>
    ((hf.differentiableOn (by norm_num)) _ (hmem p hp)).hasFDerivWithinAt.comp p
      (hΦd p).hasFDerivWithinAt hmem
  have hder : ∀ p ∈ timeRect a b, ∀ d, rectDeriv (f ∘ Φ) a b d p =
      fderivWithin ℝ f N (Φ p) (fderiv ℝ Φ p d) := fun p hp d => by
    rw [rectDeriv, (hw p hp).fderivWithin
      (((uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc hab)) p hp)]
    rfl
  have hside : ∀ s ∈ Icc (0 : ℝ) 1, (∀ t ∈ Icc a b, (Φ (s, t)).1 = 0 ∨ (Φ (s, t)).1 = 1) →
      ∀ t ∈ Icc a b, f (Φ (s, t)) ∈ L ∧ rectDeriv (f ∘ Φ) a b (0, 1) (s, t) ∈ L :=
    fun s hs h t ht => ⟨hL _ (hmem _ ⟨hs, ht⟩) (h t ht),
      rectDeriv_mem_of_edge hab hs ht (hw _ ⟨hs, ht⟩).differentiableWithinAt
        fun τ hτ => hL _ (hmem _ ⟨hs, hτ⟩) (h τ hτ)⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨⟨hab, by positivity, hf.comp contDiff_polarMap.contDiffOn hmem, hΩ, fun t ht => ?_,
    fun t ht => ?_, fun p hp => ?_⟩, hder⟩
  · rcases hedge with hper | hedge
    · have hd : fderiv ℝ Φ (1, t) (0, 1) = fderiv ℝ Φ (0, t) (0, 1) := by
        have h : ∀ s : ℝ, HasDerivAt (fun τ => Φ (s, τ)) (fderiv ℝ Φ (s, t) (0, 1)) t := fun s =>
          (hΦd (s, t)).comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))
        have h0 := h 0
        simp only [hper] at h0
        exact (h 1).unique h0
      rw [hder _ ⟨h11, ht⟩, hder _ ⟨h01, ht⟩, hd, show Φ (1, t) = Φ (0, t) from (hper t).symm]
      simp only [Function.comp_apply, hper t]
    · obtain ⟨h₀, h₀'⟩ := hside 0 h01 (fun τ hτ => (hedge τ hτ).1) t ht
      obtain ⟨h₁, h₁'⟩ := hside 1 h11 (fun τ hτ => (hedge τ hτ).2) t ht
      simp only [Function.comp_apply]
      rw [hΩL _ h₁ _ h₁', hΩL _ h₀ _ h₀']
  · rcases hedge with hper | hedge
    · simp only [Function.comp_apply, hper t, hΩ]
    · exact hΩL _ (hside 0 h01 (fun τ hτ => (hedge τ hτ).1) t ht).1 _
        (hside 1 h11 (fun τ hτ => (hedge τ hτ).2) t ht).1
  · rw [hder p hp, hder p hp, fderiv_polarMap_fst, fderiv_polarMap_snd]
    obtain ⟨m, n⟩ := polarVelocity κ θ₀ p
    set T := fderivWithin ℝ f N (Φ p)
    have hT : ∀ x y : ℝ, T (x, y) = x • T (1, 0) + y • T (0, 1) := fun x y => by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    have hn : ∀ x y : ℝ, ‖T (x, y)‖ ^ 2 ≤
        (x ^ 2 + y ^ 2) * (‖T (1, 0)‖ ^ 2 + ‖T (0, 1)‖ ^ 2) := fun x y => by
      have h1 : ‖T (x, y)‖ ≤ |x| * ‖T (1, 0)‖ + |y| * ‖T (0, 1)‖ := by
        rw [hT]
        simpa [norm_smul] using norm_add_le (x • T (1, 0)) (y • T (0, 1))
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
      nlinarith [sq_abs x, sq_abs y, sq_nonneg (|x| * ‖T (0, 1)‖ - |y| * ‖T (1, 0)‖)]
    have hskew : Ω (T (0, 1)) (T (1, 0)) = -Ω (T (1, 0)) (T (0, 1)) := by
      have := hΩ (T (1, 0) + T (0, 1))
      simp only [map_add, add_apply, hΩ] at this
      linarith
    have hω : Ω (T (m, n)) (T (-n, m)) = (m ^ 2 + n ^ 2) * Ω (T (1, 0)) (T (0, 1)) := by
      rw [hT m n, hT (-n) m]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hΩ, hskew]
      ring
    rw [hω]
    have h1 := hn m n
    have h2 := hn (-n) m
    have h3 := mul_le_mul_of_nonneg_left (htame _ (hmem p hp))
      (show 0 ≤ m ^ 2 + n ^ 2 by positivity)
    nlinarith

include hΩ hΩL hc hη hf htame hL hE in
/-- The energy of a rectangle in polar coordinates is at most the energy of the map. -/
theorem integral_rectDensity_comp_polarMap_le (hκ : 0 < κ) (hκ' : κ ≤ 2 * π) (hab : a < b)
    (hmem : ∀ p ∈ timeRect a b, polarMap z κ θ₀ p ∈ N)
    (hedge : (∀ t, polarMap z κ θ₀ (0, t) = polarMap z κ θ₀ (1, t)) ∨
      ∀ t ∈ Icc a b, ((polarMap z κ θ₀ (0, t)).1 = 0 ∨ (polarMap z κ θ₀ (0, t)).1 = 1) ∧
        ((polarMap z κ θ₀ (1, t)).1 = 0 ∨ (polarMap z κ θ₀ (1, t)).1 = 1)) :
    ∫ t in a..b, rectDensity Ω (f ∘ polarMap z κ θ₀) a b t ≤ η := by
  obtain ⟨h, hder⟩ := isTamedRect_comp_polarMap hΩ hΩL hc hf htame hL hab hmem hedge
  set Φ := polarMap z κ θ₀
  set G : ℝ × ℝ → ℝ := fun x =>
    Ω (fderivWithin ℝ f N x (1, 0)) (fderivWithin ℝ f N x (0, 1)) with hG
  set k : ℝ × ℝ → ℝ := fun p => Ω (rectDeriv (f ∘ Φ) a b (1, 0) p) (rectDeriv (f ∘ Φ) a b (0, 1) p)
    with hk
  set O : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo a b
  have hO : O ⊆ timeRect a b := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hOm : MeasurableSet O := measurableSet_Ioo.prod measurableSet_Ioo
  have hkc : ContinuousOn k (timeRect a b) := h.continuousOn_integrand
  have hki : IntegrableOn k (Icc 0 1 ×ˢ Icc a b) :=
    hkc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hae : (Ioc (0 : ℝ) 1 ×ˢ Ioc a b : Set (ℝ × ℝ)) =ᵐ[volume] O := by
    rw [Measure.volume_eq_prod]
    exact (Measure.set_prod_ae_eq Ioo_ae_eq_Ioc Ioo_ae_eq_Ioc).symm
  have h1 : ∫ t in a..b, rectDensity Ω (f ∘ Φ) a b t = ∫ p in O, k p := by
    rw [show (∫ t in a..b, rectDensity Ω (f ∘ Φ) a b t) =
        ∫ t in a..b, ∫ s in (0 : ℝ)..1, k (s, t) from rfl,
      ← integral_segment_swap hkc le_rfl hab.le le_rfl, ← setIntegral_congr_set hae,
      Measure.volume_eq_prod, setIntegral_prod _ (by
        rw [← Measure.volume_eq_prod]
        exact hki.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))]
    simp only [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hab.le]
  have h2 : ∀ p ∈ O, ENNReal.ofReal (k p) =
      ENNReal.ofReal |(fderiv ℝ Φ p).det| * ENNReal.ofReal (G (Φ p)) := by
    intro p hp
    rw [← ENNReal.ofReal_mul (abs_nonneg _), det_fderiv_polarMap, abs_of_nonneg (sq_nonneg _)]
    congr 1
    simp only [hk, hG]
    rw [hder p (hO hp), hder p (hO hp), fderiv_polarMap_fst, fderiv_polarMap_snd]
    set T := fderivWithin ℝ f N (Φ p)
    have hv : (polarVelocity κ θ₀ p).1 ^ 2 + (polarVelocity κ θ₀ p).2 ^ 2 =
        (κ * Real.exp (-κ * p.2)) ^ 2 := by
      simp only [polarVelocity]
      linear_combination (κ * Real.exp (-κ * p.2)) ^ 2 * Real.sin_sq_add_cos_sq (κ * p.1 + θ₀)
    generalize polarVelocity κ θ₀ p = v at hv ⊢
    obtain ⟨m, n⟩ := v
    have hT : ∀ x y : ℝ, T (x, y) = x • T (1, 0) + y • T (0, 1) := fun x y => by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    have hskew : Ω (T (0, 1)) (T (1, 0)) = -Ω (T (1, 0)) (T (0, 1)) := by
      have := hΩ (T (1, 0) + T (0, 1))
      simp only [map_add, add_apply, hΩ] at this
      linarith
    rw [← hv, hT m n, hT (-n) m]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hΩ, hskew]
    ring
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [h1]
  refine (ENNReal.ofReal_le_ofReal_iff hη).1 ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hki.mono_set hO)
    ((ae_restrict_mem hOm).mono fun p hp =>
      (mul_nonneg h.pos.le (by positivity)).trans (h.tamed p (hO hp))),
    setLIntegral_congr_fun hOm h2,
    ← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hOm
      (fun p _ => ((contDiff_polarMap (n := 1)).differentiable one_ne_zero
        p).hasFDerivAt.hasFDerivWithinAt)
      ((injOn_polarMap hκ hκ').mono (prod_mono Subset.rfl (subset_univ _)))
      fun x => ENNReal.ofReal (G x)]
  exact (lintegral_mono_set (image_subset_iff.2 fun p hp => hmem p (hO hp))).trans hE

include hΩ hΩL hc hη hN hf htame hL hE in
/-- About a centre some circle of the coordinates, of radius between `3 D / 4` and `D`, has all
its values near the value at the centre. -/
theorem exists_radius_norm_sub_le {D : ℝ} (hD : 0 < D) (hz : z ∈ N) (hκ : 0 < κ)
    (hκ' : κ ≤ 2 * π)
    (hmem : ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → Real.exp (-κ * p.2) ≤ D →
      polarMap z κ θ₀ p ∈ N)
    (hcov : ∀ x ∈ N, x ≠ z → ∃ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 ∧ polarMap z κ θ₀ p = x)
    (hedge : (∀ t, polarMap z κ θ₀ (0, t) = polarMap z κ θ₀ (1, t)) ∨
      ∀ t, ((polarMap z κ θ₀ (0, t)).1 = 0 ∨ (polarMap z κ θ₀ (0, t)).1 = 1) ∧
        ((polarMap z κ θ₀ (1, t)).1 = 0 ∨ (polarMap z κ θ₀ (1, t)).1 = 1)) :
    ∃ r ∈ Icc (3 * D / 4) D, ∀ x ∈ N, (x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2 = r ^ 2 →
      ‖f x - f z‖ ≤ (1 / Real.sqrt (Real.log (4 / 3) / (2 * π) * (c / 2)) +
        4 * Real.sqrt ((‖Ω‖ / (2 * (c / 2)) + 1) / (c / 2))) * Real.sqrt η := by
  set Φ := polarMap z κ θ₀ with hΦ
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  set l := Real.log (4 / 3) with hl
  have hl0 : 0 < l := Real.log_pos (by norm_num)
  set K := 4 * Real.sqrt ((‖Ω‖ / (2 * (c / 2)) + 1) / (c / 2)) with hKdef
  set a₀ := -Real.log D / κ
  set ℓ := l / κ
  have hℓ : 0 < ℓ := div_pos hl0 hκ
  have hexp : ∀ t, a₀ ≤ t → Real.exp (-κ * t) ≤ D := fun t ht => by
    rw [← Real.exp_log hD, Real.exp_le_exp]
    rw [div_le_iff₀ hκ] at ht
    linarith
  have hrect : ∀ b, ∀ p ∈ timeRect a₀ b, Φ p ∈ N := fun b p hp =>
    hmem p hp.1 (hexp _ hp.2.1)
  have hedge' : ∀ b, (∀ t, Φ (0, t) = Φ (1, t)) ∨ ∀ t ∈ Icc a₀ b,
      ((Φ (0, t)).1 = 0 ∨ (Φ (0, t)).1 = 1) ∧ ((Φ (1, t)).1 = 0 ∨ (Φ (1, t)).1 = 1) := fun b =>
    hedge.imp id fun h t _ => h t
  -- a segment of small length, independently of the end of the rectangle
  have hlt : a₀ < a₀ + ℓ := by linarith
  obtain ⟨h₀, hder₀⟩ := isTamedRect_comp_polarMap hΩ hΩL hc hf htame hL hlt (hrect _) (hedge' _)
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hlt.le)
    h₀.continuousOn_rectDensity
  have hseg : segmentLength (f ∘ Φ) a₀ (a₀ + ℓ) t₀ ≤
      1 / Real.sqrt (l / (2 * π) * (c / 2)) * Real.sqrt η := by
    have h1 : ℓ * rectDensity Ω (f ∘ Φ) a₀ (a₀ + ℓ) t₀ ≤ η := by
      refine le_trans ?_ (integral_rectDensity_comp_polarMap_le hΩ hΩL hc hη hf htame hL hE hκ
        hκ' hlt (hrect _) (hedge' _))
      have := intervalIntegral.integral_mono_on hlt.le (intervalIntegrable_const (μ := volume))
        (h₀.continuousOn_rectDensity.intervalIntegrable_of_Icc hlt.le) fun t ht => hmin ht
      simpa using this
    have hρ := h₀.rectDensity_nonneg ht₀
    have hℓ' : l / (2 * π) ≤ ℓ := div_le_div_of_nonneg_left hl0.le hκ hκ'
    rw [one_div_mul_eq_div, ← Real.sqrt_div hη]
    refine Real.le_sqrt_of_sq_le ((h₀.sq_segmentLength_le ht₀).trans ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hℓ' hρ]
  refine ⟨Real.exp (-κ * t₀), ⟨?_, hexp t₀ ht₀.1⟩, fun x hx hxr => ?_⟩
  · have hκt : κ * t₀ ≤ -Real.log D + l := by
      have := mul_le_mul_of_nonneg_left ht₀.2 hκ.le
      rwa [mul_add, mul_div_cancel₀ _ hκ.ne', mul_div_cancel₀ _ hκ.ne'] at this
    calc 3 * D / 4 = Real.exp (Real.log D - l) := by
          rw [Real.exp_sub, Real.exp_log hD, Real.exp_log (by norm_num)]
          ring
      _ ≤ Real.exp (-κ * t₀) := Real.exp_le_exp.2 (by linarith)
  have hne : x ≠ z := by
    rintro rfl
    have h0 := pow_pos (Real.exp_pos (-κ * t₀)) 2
    rw [← hxr] at h0
    simp at h0
  obtain ⟨p, hp1, hpx⟩ := hcov x hx hne
  have hp2 : p.2 = t₀ := by
    have h : Real.exp (-κ * p.2) = Real.exp (-κ * t₀) := by
      refine (pow_left_inj₀ (Real.exp_pos _).le (Real.exp_pos _).le two_ne_zero).1 ?_
      rw [← sq_add_sq_polarMap_sub (z := z) (θ₀ := θ₀) p, ← hΦ, hpx, hxr]
    exact mul_left_cancel₀ (neg_ne_zero.2 hκ.ne') (Real.exp_injective h)
  -- far along the rectangle the values tend to that at the centre and the segments shrink
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.1 (hf.continuousOn z hz) (ε / 2)
    (half_pos hε)
  obtain ⟨r₁, hr₁, hbound⟩ := Metric.continuousWithinAt_iff.1
    ((hf.continuousOn_fderivWithin hN (by norm_num)).norm z hz) 1 one_pos
  obtain ⟨T, hT₀, hT₁, hT₂⟩ : ∃ T, a₀ + ℓ < T ∧ Real.exp (-κ * T) < min δ r₁ ∧
      (‖fderivWithin ℝ f N z‖ + 1) * (κ * Real.exp (-κ * T)) ≤ ε / 2 := by
    have hlim : Tendsto (fun T : ℝ => Real.exp (-κ * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hκ))
    have hlim' : Tendsto (fun T : ℝ => (‖fderivWithin ℝ f N z‖ + 1) * (κ * Real.exp (-κ * T)))
        atTop (𝓝 0) := by
      simpa using (hlim.const_mul κ).const_mul (‖fderivWithin ℝ f N z‖ + 1)
    exact ((eventually_gt_atTop (a₀ + ℓ)).and ((hlim.eventually_lt_const (lt_min hδ hr₁)).and
      (hlim'.eventually_le_const (half_pos hε)))).exists
  have haT : a₀ < T := hlt.trans hT₀
  obtain ⟨hT, hder⟩ := isTamedRect_comp_polarMap hΩ hΩL hc hf htame hL haT (hrect _) (hedge' _)
  have ht₀T : t₀ ∈ Icc a₀ T := ⟨ht₀.1, ht₀.2.trans hT₀.le⟩
  have hTT : T ∈ Icc a₀ T := right_mem_Icc.2 haT.le
  have hp : p ∈ timeRect a₀ T := ⟨hp1, hp2 ▸ ht₀T⟩
  have hq : (p.1, T) ∈ timeRect a₀ T := ⟨hp1, hTT⟩
  have hmove := hT.norm_sub_le (z := (p.1, T)) (z' := p) hq hp
  have hseg₀ : segmentLength (f ∘ Φ) a₀ T p.2 = segmentLength (f ∘ Φ) a₀ (a₀ + ℓ) t₀ := by
    rw [hp2]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    change ‖rectDeriv (f ∘ polarMap z κ θ₀) a₀ T (1, 0) (s, t₀)‖ =
      ‖rectDeriv (f ∘ polarMap z κ θ₀) a₀ (a₀ + ℓ) (1, 0) (s, t₀)‖
    rw [hder (s, t₀) ⟨hs, ht₀T⟩, hder₀ (s, t₀) ⟨hs, ht₀⟩]
  have hnear : ∀ s ∈ Icc (0 : ℝ) 1, Φ (s, T) ∈ N ∧ dist (Φ (s, T)) z < min δ r₁ := fun s hs =>
    ⟨hrect T _ ⟨hs, hTT⟩, (dist_polarMap.1).trans_lt hT₁⟩
  have hsegT : segmentLength (f ∘ Φ) a₀ T T ≤ ε / 2 := by
    refine le_trans ?_ hT₂
    refine (intervalIntegral.integral_mono_on zero_le_one
      ((continuousOn_rect_segment (hT.continuousOn_rectDeriv _).norm
        hTT).intervalIntegrable_of_Icc zero_le_one)
      (intervalIntegrable_const (c := (‖fderivWithin ℝ f N z‖ + 1) * (κ * Real.exp (-κ * T))))
      fun s hs => ?_).trans_eq (by simp)
    obtain ⟨hsN, hsd⟩ := hnear s hs
    have hb := hbound hsN (hsd.trans_le (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at hb
    rw [hder (s, T) ⟨hs, hTT⟩]
    refine ((fderivWithin ℝ f N (Φ (s, T))).le_opNorm _).trans (mul_le_mul (by linarith)
      ?_ (norm_nonneg _) (by positivity))
    simpa [hΦ, abs_of_pos hκ] using (norm_fderiv_polarMap_le (z₀ := z) (κ := κ) (θ₀ := θ₀)
      (p := (s, T))).1
  have hfT : ‖f (Φ (p.1, T)) - f z‖ ≤ ε / 2 := by
    obtain ⟨hsN, hsd⟩ := hnear p.1 hp1
    rw [← dist_eq_norm]
    exact (hclose hsN (hsd.trans_le (min_le_left _ _))).le
  have henergy : Real.sqrt (∫ t in a₀..T, rectDensity Ω (f ∘ Φ) a₀ T t) ≤ Real.sqrt η :=
    Real.sqrt_le_sqrt (integral_rectDensity_comp_polarMap_le hΩ hΩL hc hη hf htame hL hE hκ hκ'
      haT (hrect _) (hedge' _))
  have hK : 0 ≤ K := by positivity
  simp only [Function.comp_apply, ← hΦ, hpx] at hmove
  rw [hseg₀, ← hKdef] at hmove
  have := norm_sub_le_norm_sub_add_norm_sub (f x) (f (Φ (p.1, T))) (f z)
  nlinarith [mul_le_mul_of_nonneg_left henergy hK]

end polar

/-- A point at distances `r` and `r'` from the ends of a segment of length `D`, for radii between
`3 D / 4` and `D`, on either side of the segment. -/
theorem exists_sq_add_sq_eq {D r r' : ℝ} (hD : 0 < D) (hr : r ∈ Icc (3 * D / 4) D)
    (hr' : r' ∈ Icc (3 * D / 4) D) :
    ∃ u h : ℝ, u ∈ Icc 0 D ∧ h ∈ Icc 0 D ∧ u ^ 2 + h ^ 2 = r ^ 2 ∧
      (u - D) ^ 2 + h ^ 2 = r' ^ 2 := by
  obtain ⟨u, hu⟩ : ∃ u, 2 * D * u = r ^ 2 - r' ^ 2 + D ^ 2 :=
    ⟨(r ^ 2 - r' ^ 2 + D ^ 2) / (2 * D), by field_simp⟩
  have hr2 : (3 * D / 4) ^ 2 ≤ r ^ 2 ∧ r ^ 2 ≤ D ^ 2 :=
    ⟨pow_le_pow_left₀ (by linarith) hr.1 2, pow_le_pow_left₀ (by linarith [hr.1]) hr.2 2⟩
  have hr2' : (3 * D / 4) ^ 2 ≤ r' ^ 2 ∧ r' ^ 2 ≤ D ^ 2 :=
    ⟨pow_le_pow_left₀ (by linarith) hr'.1 2, pow_le_pow_left₀ (by linarith [hr'.1]) hr'.2 2⟩
  have hu0 : 0 ≤ u := nonneg_of_mul_nonneg_right (hu ▸ (by nlinarith)) (by positivity : 0 < 2 * D)
  have hu1 : u ≤ 3 * D / 4 := by nlinarith
  have hh : 0 ≤ r ^ 2 - u ^ 2 := by nlinarith
  refine ⟨u, Real.sqrt (r ^ 2 - u ^ 2), ⟨hu0, by linarith⟩,
    ⟨Real.sqrt_nonneg _, ?_⟩, ?_, ?_⟩
  · exact (Real.sqrt_le_left hD.le).2 (by nlinarith)
  · rw [Real.sq_sqrt hh]; ring
  · rw [Real.sq_sqrt hh]; linear_combination -hu

/-- Every number is its absolute value with a sign. -/
theorem exists_sign_abs_mul (x : ℝ) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ |x| * σ = x := by
  rcases le_total 0 x with h | h
  · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, mul_one]⟩
  · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h]; ring⟩

section square

variable (hΩ : ∀ v, Ω v v = 0) (hΩL : ∀ v ∈ L, ∀ v' ∈ L, Ω v v' = 0) (hc : 0 < c) (hη : 0 ≤ η)
  (hN : UniqueDiffOn ℝ N) (hf : ContDiffOn ℝ 2 f N)
  (htame : ∀ z ∈ N, c * (‖fderivWithin ℝ f N z (1, 0)‖ ^ 2 + ‖fderivWithin ℝ f N z (0, 1)‖ ^ 2) ≤
    Ω (fderivWithin ℝ f N z (1, 0)) (fderivWithin ℝ f N z (0, 1)))
  (hL : ∀ z ∈ N, z.1 = 0 ∨ z.1 = 1 → f z ∈ L)
  (hE : ∫⁻ z in N, ENNReal.ofReal
    (Ω (fderivWithin ℝ f N z (1, 0)) (fderivWithin ℝ f N z (0, 1))) ≤ ENNReal.ofReal η)
  {w : ℝ × ℝ} {R : ℝ}
  (hmemN : ∀ x : ℝ × ℝ, x ∈ N ↔
    (|x.1 - w.1| ≤ 2 * R ∧ |x.2 - w.2| ≤ 2 * R) ∧ 0 ≤ x.1 ∧ x.1 ≤ 1)

include hΩ hΩL hc hη hN hf htame hL hE hmemN

/-- In a square piece of the strip, some circle or half circle about an admissible centre has
all its values near the value at the centre. -/
theorem exists_circle {z : ℝ × ℝ} {D : ℝ} (hD : 0 < D) (hR8 : R ≤ 1 / 8)
    (hz1 : |z.1 - w.1| + D ≤ 2 * R) (hz2 : |z.2 - w.2| + D ≤ 2 * R)
    (hside : z.1 = 0 ∨ z.1 = 1 ∨ (D ≤ z.1 ∧ z.1 + D ≤ 1)) :
    ∃ r ∈ Icc (3 * D / 4) D, ∀ x ∈ N, (x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2 = r ^ 2 →
      ‖f x - f z‖ ≤ (1 / Real.sqrt (Real.log (4 / 3) / (2 * π) * (c / 2)) +
        4 * Real.sqrt ((‖Ω‖ / (2 * (c / 2)) + 1) / (c / 2))) * Real.sqrt η := by
  have hzN : z ∈ N := (hmemN z).2 ⟨⟨by linarith, by linarith⟩, by
    rcases hside with h | h | ⟨h, h'⟩ <;> constructor <;> linarith⟩
  have hbox : ∀ κ θ₀ (p : ℝ × ℝ), Real.exp (-κ * p.2) ≤ D →
      0 ≤ (polarMap z κ θ₀ p).1 → (polarMap z κ θ₀ p).1 ≤ 1 → polarMap z κ θ₀ p ∈ N := by
    intro κ θ₀ p hp h0 h1
    have hd := (dist_polarMap (z₀ := z) (κ := κ) (θ₀ := θ₀) (p := p)).1.trans hp
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hd
    refine (hmemN _).2 ⟨⟨?_, ?_⟩, h0, h1⟩
    · linarith [abs_sub_le (polarMap z κ θ₀ p).1 z.1 w.1]
    · linarith [abs_sub_le (polarMap z κ θ₀ p).2 z.2 w.2]
  have hfst : ∀ κ θ₀ (p : ℝ × ℝ), Real.exp (-κ * p.2) ≤ D →
      |(polarMap z κ θ₀ p).1 - z.1| ≤ D := fun κ θ₀ p hp =>
    ((le_max_left _ _).trans (dist_polarMap (z₀ := z) (κ := κ) (θ₀ := θ₀) (p := p)).1).trans hp
  have hsin : ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 →
      0 ≤ Real.exp (-π * p.2) * Real.sin (π * p.1) := fun p hp => mul_nonneg (Real.exp_pos _).le
    (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hp.1)
      (mul_le_of_le_one_right Real.pi_pos.le hp.2))
  have hhalf : D ≤ 1 := by linarith [abs_nonneg (z.1 - w.1)]
  rcases hside with h | h | ⟨h, h'⟩
  · refine exists_radius_norm_sub_le hΩ hΩL hc hη hN hf htame hL hE (θ₀ := -(π / 2))
      hD hzN Real.pi_pos (by linarith [Real.pi_pos]) (fun p hp1 hp => hbox _ _ p hp ?_ ?_)
      (fun x hx hne => exists_polarMap_eq_right hne (h ▸ ((hmemN x).1 hx).2.1))
      (Or.inr fun t => ⟨Or.inl ?_, Or.inl ?_⟩)
    · simp only [polarMap, ← sub_eq_add_neg, Real.cos_sub_pi_div_two, h, zero_add]
      exact hsin p hp1
    · linarith [(abs_le.1 (hfst π (-(π / 2)) p hp)).2]
    · simp [polarMap, h]
    · simp [polarMap, h, show π + -(π / 2) = π / 2 by ring]
  · refine exists_radius_norm_sub_le hΩ hΩL hc hη hN hf htame hL hE (θ₀ := π / 2)
      hD hzN Real.pi_pos (by linarith [Real.pi_pos]) (fun p hp1 hp => hbox _ _ p hp ?_ ?_)
      (fun x hx hne => exists_polarMap_eq_left hne (h.symm ▸ ((hmemN x).1 hx).2.2))
      (Or.inr fun t => ⟨Or.inr ?_, Or.inr ?_⟩)
    · linarith [(abs_le.1 (hfst π (π / 2) p hp)).1]
    · simp only [polarMap, Real.cos_add_pi_div_two, h]
      linarith [hsin p hp1]
    · simp [polarMap, h]
    · simp [polarMap, h, Real.cos_add_pi_div_two]
  · refine exists_radius_norm_sub_le hΩ hΩL hc hη hN hf htame hL hE (θ₀ := 0)
      hD hzN Real.two_pi_pos le_rfl (fun p hp1 hp => hbox _ _ p hp ?_ ?_)
      (fun x _ hne => exists_polarMap_eq_full hne)
      (Or.inl fun t => by simp [polarMap])
    · linarith [(abs_le.1 (hfst (2 * π) 0 p hp)).1]
    · linarith [(abs_le.1 (hfst (2 * π) 0 p hp)).2]

/-- One step between two admissible centres on a horizontal or vertical line. -/
theorem norm_sub_le_step (hR8 : R ≤ 1 / 8) (z : ℝ × ℝ) (D v₁ v₂ τ : ℝ) (hD : 0 ≤ D)
    (hv : v₁ ^ 2 + v₂ ^ 2 = 1) (hτ : τ ^ 2 = 1) (hz1 : |z.1 - w.1| + D ≤ 2 * R)
    (hz2 : |z.2 - w.2| + D ≤ 2 * R) (hz1' : |z.1 + D * v₁ - w.1| + D ≤ 2 * R)
    (hz2' : |z.2 + D * v₂ - w.2| + D ≤ 2 * R)
    (hside : 0 < D → z.1 = 0 ∨ z.1 = 1 ∨ (D ≤ z.1 ∧ z.1 + D ≤ 1))
    (hside' : 0 < D → z.1 + D * v₁ = 0 ∨ z.1 + D * v₁ = 1 ∨
      (D ≤ z.1 + D * v₁ ∧ z.1 + D * v₁ + D ≤ 1))
    (hx : ∀ u ∈ Icc 0 D, ∀ h ∈ Icc 0 D, z.1 + u * v₁ - τ * h * v₂ ∈ Icc (0 : ℝ) 1) :
    ‖f (z.1 + D * v₁, z.2 + D * v₂) - f z‖ ≤
      2 * (1 / Real.sqrt (Real.log (4 / 3) / (2 * π) * (c / 2)) +
        4 * Real.sqrt ((‖Ω‖ / (2 * (c / 2)) + 1) / (c / 2))) * Real.sqrt η := by
  rcases eq_or_lt_of_le hD with hD0 | hD0
  · simp only [← hD0, zero_mul, add_zero, Prod.mk.eta, sub_self, norm_zero]
    positivity
  obtain ⟨r, hr, hbr⟩ :=
    exists_circle hΩ hΩL hc hη hN hf htame hL hE hmemN hD0 hR8 hz1 hz2 (hside hD0)
  obtain ⟨r', hr', hbr'⟩ := exists_circle hΩ hΩL hc hη hN hf htame hL hE hmemN
    (z := (z.1 + D * v₁, z.2 + D * v₂)) hD0 hR8 hz1' hz2' (hside' hD0)
  obtain ⟨u, h, hu, hh, h1, h2⟩ := exists_sq_add_sq_eq hD0 hr hr'
  set x : ℝ × ℝ := (z.1 + u * v₁ - τ * h * v₂, z.2 + u * v₂ + τ * h * v₁) with hxdef
  have hxz : (x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2 = r ^ 2 := by
    simp only [hxdef]
    linear_combination h1 + (u ^ 2 + τ ^ 2 * h ^ 2) * hv + h ^ 2 * hτ
  have hxz' : (x.1 - (z.1 + D * v₁)) ^ 2 + (x.2 - (z.2 + D * v₂)) ^ 2 = r' ^ 2 := by
    simp only [hxdef]
    linear_combination h2 + ((u - D) ^ 2 + τ ^ 2 * h ^ 2) * hv + h ^ 2 * hτ
  have habs : ∀ a b : ℝ, a ^ 2 + b ^ 2 = r ^ 2 → |a| ≤ D ∧ |b| ≤ D := fun a b hab =>
    have hrD : r ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith [hr.1]) hr.2 2
    ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg b]) hD,
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg a]) hD⟩
  obtain ⟨ha, hb⟩ := habs _ _ hxz
  have hxN : x ∈ N := (hmemN x).2 ⟨⟨by linarith [abs_sub_le x.1 z.1 w.1],
    by linarith [abs_sub_le x.2 z.2 w.2]⟩, hx u hu h hh⟩
  have b1 := hbr x hxN hxz
  have b2 := hbr' x hxN hxz'
  rw [norm_sub_rev] at b2
  linarith [norm_sub_le_norm_sub_add_norm_sub (f (z.1 + D * v₁, z.2 + D * v₂)) (f x) (f z)]

/-- Near an edge every point is two steps from the shadow of the centre on the edge. -/
theorem norm_sub_le_edge (hR : 0 < R) (hR8 : R ≤ 1 / 8) {e d : ℝ}
    (hed : (e = 0 ∧ d = 1) ∨ (e = 1 ∧ d = -1)) (hew : |e - w.1| ≤ R / 2) {p : ℝ × ℝ}
    (hp : (|p.1 - w.1| ≤ R / 4 ∧ |p.2 - w.2| ≤ R / 4) ∧ 0 ≤ p.1 ∧ p.1 ≤ 1) :
    ‖f p - f (e, w.2)‖ ≤ 4 * (1 / Real.sqrt (Real.log (4 / 3) / (2 * π) * (c / 2)) +
        4 * Real.sqrt ((‖Ω‖ / (2 * (c / 2)) + 1) / (c / 2))) * Real.sqrt η := by
  obtain ⟨⟨h1, h2⟩, h0, h1'⟩ := hp
  have hd : |p.1 - e| * d = p.1 - e := by
    rcases hed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith)]; ring
  have hpe : |p.1 - e| ≤ 3 * R / 4 := by
    linarith [abs_sub_le p.1 w.1 e, abs_sub_comm e w.1]
  have hside : e = 0 ∨ e = 1 := hed.imp And.left And.left
  have hs1 := norm_sub_le_step hΩ hΩL hc hη hN hf htame hL hE hmemN hR8
    (e, p.2) |p.1 - e| d 0 1 (abs_nonneg _)
    (by rcases hed with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num) (one_pow 2) (by linarith)
    (by linarith) (by simp only [hd, add_sub_cancel]; linarith)
    (by simp only [mul_zero, add_zero]; linarith) (fun _ => hside.imp id Or.inl)
    (fun _ => Or.inr (Or.inr (by
      simp only [hd, add_sub_cancel]
      rcases hed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [abs_of_nonneg (by linarith : 0 ≤ p.1 - 0)] at hpe ⊢
        constructor <;> linarith
      · rw [abs_of_nonpos (by linarith : p.1 - 1 ≤ 0)] at hpe ⊢
        constructor <;> linarith)))
    (fun u hu h _ => by
      have := hu.2.trans hpe
      rcases hed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        constructor <;> linarith [hu.1, mul_one u, mul_neg_one u])
  simp only [hd, add_sub_cancel, mul_zero, add_zero, Prod.mk.eta] at hs1
  obtain ⟨σ, hσ, hσy⟩ := exists_sign_abs_mul (p.2 - w.2)
  have hs2 := norm_sub_le_step hΩ hΩL hc hη hN hf htame hL hE hmemN hR8
    (e, w.2) |p.2 - w.2| 0 σ (-(d * σ)) (abs_nonneg _)
    (by rcases hσ with rfl | rfl <;> norm_num)
    (by rcases hσ with rfl | rfl <;> rcases hed with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num)
    (by linarith) (by simp only [sub_self, abs_zero]; linarith)
    (by simp only [mul_zero, add_zero]; linarith)
    (by simp only [hσy, add_sub_cancel]; linarith) (fun _ => hside.imp id Or.inl)
    (fun _ => by simp only [mul_zero, add_zero]; exact hside.imp id Or.inl)
    (fun u _ h hh => by
      have := hh.2.trans h2
      rcases hσ with rfl | rfl <;> rcases hed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        constructor <;> linarith [hh.1])
  simp only [hσy, add_sub_cancel, mul_zero, add_zero] at hs2
  linarith [norm_sub_le_norm_sub_add_norm_sub (f p) (f (e, p.2)) (f (e, w.2))]

/-- Away from the edges every point is two steps from the centre. -/
theorem norm_sub_le_interior (hR : 0 < R) (hR8 : R ≤ 1 / 8) (hwl : R / 2 < w.1)
    (hwr : R / 2 < 1 - w.1) {p : ℝ × ℝ}
    (hp : (|p.1 - w.1| ≤ R / 4 ∧ |p.2 - w.2| ≤ R / 4) ∧ 0 ≤ p.1 ∧ p.1 ≤ 1) :
    ‖f p - f w‖ ≤ 4 * (1 / Real.sqrt (Real.log (4 / 3) / (2 * π) * (c / 2)) +
        4 * Real.sqrt ((‖Ω‖ / (2 * (c / 2)) + 1) / (c / 2))) * Real.sqrt η := by
  obtain ⟨⟨h1, h2⟩, h0, h1'⟩ := hp
  obtain ⟨σ, hσ, hσx⟩ := exists_sign_abs_mul (p.1 - w.1)
  obtain ⟨ρ, hρ, hρy⟩ := exists_sign_abs_mul (p.2 - w.2)
  obtain ⟨hx1, hx2⟩ := abs_le.1 h1
  have hs1 := norm_sub_le_step hΩ hΩL hc hη hN hf htame hL hE hmemN hR8
    w |p.1 - w.1| σ 0 1 (abs_nonneg _)
    (by rcases hσ with rfl | rfl <;> norm_num) (one_pow 2)
    (by simp only [sub_self, abs_zero]; linarith) (by simp only [sub_self, abs_zero]; linarith)
    (by simp only [hσx, add_sub_cancel]; linarith)
    (by simp only [mul_zero, add_zero, sub_self, abs_zero]; linarith)
    (fun _ => Or.inr (Or.inr ⟨by linarith, by linarith⟩))
    (fun _ => Or.inr (Or.inr (by simp only [hσx, add_sub_cancel]; constructor <;> linarith)))
    (fun u hu h _ => by
      have := hu.2.trans h1
      rcases hσ with rfl | rfl <;> constructor <;> linarith [hu.1])
  simp only [hσx, add_sub_cancel, mul_zero, add_zero] at hs1
  have hs2 := norm_sub_le_step hΩ hΩL hc hη hN hf htame hL hE hmemN hR8
    (p.1, w.2) |p.2 - w.2| 0 ρ 1 (abs_nonneg _)
    (by rcases hρ with rfl | rfl <;> norm_num) (one_pow 2)
    (by linarith) (by simp only [sub_self, abs_zero]; linarith)
    (by simp only [mul_zero, add_zero]; linarith)
    (by simp only [hρy, add_sub_cancel]; linarith)
    (fun _ => Or.inr (Or.inr ⟨by linarith, by linarith⟩))
    (fun _ => Or.inr (Or.inr (by simp only [mul_zero, add_zero]; constructor <;> linarith)))
    (fun u _ h hh => by
      have := hh.2.trans h2
      rcases hρ with rfl | rfl <;> constructor <;> linarith [hh.1])
  simp only [hρy, add_sub_cancel, mul_zero, add_zero, Prod.mk.eta] at hs2
  linarith [norm_sub_le_norm_sub_add_norm_sub (f p) (f (p.1, w.2)) (f w)]

end square

/-- **Small energy gives small oscillation** in a chart with a constant taming form. -/
theorem exists_norm_sub_le_of_tamed (hΩ : ∀ v, Ω v v = 0) {L : Submodule ℝ V}
    (hΩL : ∀ v ∈ L, ∀ v' ∈ L, Ω v v' = 0) {c : ℝ} (hc : 0 < c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : ℝ × ℝ → V) (w : ℝ × ℝ) (R η : ℝ),
      w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) → 0 < R → R ≤ 1 / 8 → 0 ≤ η →
      ContDiffOn ℝ 2 f (closedBall w (2 * R) ∩ Icc (0 : ℝ) 1 ×ˢ univ) →
      (∀ z ∈ ball w (2 * R) ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
        c * (‖fderiv ℝ f z (1, 0)‖ ^ 2 + ‖fderiv ℝ f z (0, 1)‖ ^ 2) ≤
          Ω (fderiv ℝ f z (1, 0)) (fderiv ℝ f z (0, 1))) →
      (∀ z ∈ closedBall w (2 * R), z.1 = 0 ∨ z.1 = 1 → f z ∈ L) →
      ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall w (2 * R),
        ENNReal.ofReal (Ω (fderiv ℝ f z (1, 0)) (fderiv ℝ f z (0, 1))) ≤ ENNReal.ofReal η →
      ∀ p ∈ closedBall w (R / 4) ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      ∀ q ∈ closedBall w (R / 4) ∩ Icc (0 : ℝ) 1 ×ˢ univ, ‖f p - f q‖ ≤ A * Real.sqrt η := by
  set A₀ := 1 / Real.sqrt (Real.log (4 / 3) / (2 * π) * (c / 2)) +
    4 * Real.sqrt ((‖Ω‖ / (2 * (c / 2)) + 1) / (c / 2)) with hA₀
  have hA₀0 : 0 ≤ A₀ := by positivity
  refine ⟨8 * A₀, by positivity, fun f w R η hw hR hR8 hη hf htame hL hE => ?_⟩
  set N := closedBall w (2 * R) ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) with hN
  obtain ⟨hw0, hw1⟩ := (mem_prod.1 hw).1
  have hmemN : ∀ x : ℝ × ℝ, x ∈ N ↔
      (|x.1 - w.1| ≤ 2 * R ∧ |x.2 - w.2| ≤ 2 * R) ∧ 0 ≤ x.1 ∧ x.1 ≤ 1 := fun x => by
    simp [hN, Prod.dist_eq, Real.dist_eq]
  -- the piece is a rectangle, the closure of the open piece
  set lo := max 0 (w.1 - 2 * R)
  set hi := min 1 (w.1 + 2 * R)
  have hlohi : lo < hi := max_lt (lt_min one_pos (by linarith)) (lt_min (by linarith) (by linarith))
  have hNeq : N = Icc lo hi ×ˢ Icc (w.2 - 2 * R) (w.2 + 2 * R) := by
    ext x
    simp only [hmemN, abs_le, lo, hi, mem_prod, mem_Icc, max_le_iff, le_min_iff]
    constructor <;> intro h <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      first
      | linarith [h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2, h.2.1, h.2.2]
      | (constructor <;> linarith [h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2, h.2.1, h.2.2])
  set O := Ioo lo hi ×ˢ Ioo (w.2 - 2 * R) (w.2 + 2 * R) with hO
  have hOball : O ⊆ ball w (2 * R) ∩ Ioo (0 : ℝ) 1 ×ˢ univ := fun x hx => by
    simp only [hO, lo, hi, mem_prod, mem_Ioo, max_lt_iff, lt_min_iff] at hx
    refine ⟨?_, ⟨hx.1.1.1, hx.1.2.1⟩, mem_univ _⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    exact ⟨⟨by linarith [hx.1.1.2], by linarith [hx.1.2.2]⟩,
      by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hNud : UniqueDiffOn ℝ N :=
    hNeq ▸ (uniqueDiffOn_Icc hlohi).prod (uniqueDiffOn_Icc (by linarith))
  have hON : O ⊆ N := hNeq ▸ prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hfd : ∀ x ∈ O, fderivWithin ℝ f N x = fderiv ℝ f x := fun x hx =>
    fderivWithin_of_mem_nhds (mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hx) hON)
  have htame' : ∀ x ∈ N,
      c * (‖fderivWithin ℝ f N x (1, 0)‖ ^ 2 + ‖fderivWithin ℝ f N x (0, 1)‖ ^ 2) ≤
        Ω (fderivWithin ℝ f N x (1, 0)) (fderivWithin ℝ f N x (0, 1)) := by
    have hD := hf.continuousOn_fderivWithin hNud (by norm_num)
    have hd : ∀ d, ContinuousOn (fun x => fderivWithin ℝ f N x d) N := fun d =>
      hD.clm_apply continuousOn_const
    have hNO : closure O = N := by
      rw [hO, closure_prod_eq, closure_Ioo hlohi.ne, closure_Ioo (by linarith), hNeq]
    intro x hx
    refine le_on_closure
      (f := fun x => c * (‖fderivWithin ℝ f N x (1, 0)‖ ^ 2 + ‖fderivWithin ℝ f N x (0, 1)‖ ^ 2))
      (g := fun x => Ω (fderivWithin ℝ f N x (1, 0)) (fderivWithin ℝ f N x (0, 1)))
      (fun y hy => ?_) ?_ ?_ (hNO.symm ▸ hx)
    · simp only [hfd y hy]
      exact htame y (hOball hy)
    · rw [hNO]
      exact continuousOn_const.mul (((hd _).norm.pow 2).add ((hd _).norm.pow 2))
    · rw [hNO]
      exact (Ω.continuous.comp_continuousOn (hd _)).clm_apply (hd _)
  have hE' : ∫⁻ x in N, ENNReal.ofReal
      (Ω (fderivWithin ℝ f N x (1, 0)) (fderivWithin ℝ f N x (0, 1))) ≤ ENNReal.ofReal η := by
    have hae : O =ᵐ[volume] N := by
      rw [hO, hNeq, Measure.volume_eq_prod]
      exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
    rw [← setLIntegral_congr hae, setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
      fun x hx => by rw [hfd x hx]]
    exact (lintegral_mono_set fun x hx => by
      exact ⟨(hOball hx).2, ball_subset_closedBall (hOball hx).1⟩).trans hE
  have hL' : ∀ x ∈ N, x.1 = 0 ∨ x.1 = 1 → f x ∈ L := fun x hx => hL x hx.1
  obtain ⟨o, ho⟩ : ∃ o : V, ∀ p ∈ closedBall w (R / 4) ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ‖f p - o‖ ≤ 4 * A₀ * Real.sqrt η := by
    have hsplit : ∀ p ∈ closedBall w (R / 4) ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        (|p.1 - w.1| ≤ R / 4 ∧ |p.2 - w.2| ≤ R / 4) ∧ 0 ≤ p.1 ∧ p.1 ≤ 1 := fun p hp => by
      simp only [mem_inter_iff, mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, mem_prod,
        mem_Icc] at hp
      exact ⟨hp.1, hp.2.1⟩
    rcases le_or_gt w.1 (R / 2) with hwl | hwl
    · refine ⟨f (0, w.2), fun p hp => norm_sub_le_edge hΩ hΩL hc hη hNud hf htame' hL' hE'
        hmemN hR hR8 (Or.inl ⟨rfl, rfl⟩) ?_ (hsplit p hp)⟩
      rwa [zero_sub, abs_neg, abs_of_nonneg hw0]
    rcases le_or_gt (1 - w.1) (R / 2) with hwr | hwr
    · refine ⟨f (1, w.2), fun p hp => norm_sub_le_edge hΩ hΩL hc hη hNud hf htame' hL' hE'
        hmemN hR hR8 (Or.inr ⟨rfl, rfl⟩) ?_ (hsplit p hp)⟩
      rwa [abs_of_nonneg (by linarith)]
    exact ⟨f w, fun p hp => norm_sub_le_interior hΩ hΩL hc hη hNud hf htame' hL' hE' hmemN hR hR8
      hwl hwr (hsplit p hp)⟩
  intro p hp q hq
  have hq' := ho q hq
  rw [norm_sub_rev] at hq'
  linarith [ho p hp, norm_sub_le_norm_sub_add_norm_sub (f p) o (f q)]

end FloerTheory.BorderedUniqueness
