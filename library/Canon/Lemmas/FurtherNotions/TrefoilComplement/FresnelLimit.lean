import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Limits that are Fresnel integrals

A family of holomorphic functions on a half strip that tends to a multiple of `exp (πitz²)`, each
decaying along the half strip, has integrals over the lower edge that tend to the Fresnel integral,
although that does not converge absolutely: the integrals over the upper edge do.  Parseval's
formula holds for the kernel `exp (-πit(u - v)²)`.

## Main results

* `FurtherNotions.TrefoilComplement.tendsto_integral_Ioi_fresnel`
* `FurtherNotions.TrefoilComplement.integral_mul_exp_fresnel`
-/

open MeasureTheory Filter Complex Set
open scoped Real Topology

noncomputable section

namespace FurtherNotions.TrefoilComplement

/-- The closed half strip to the right of the segment from `0` to `δi`. -/
def upperHalfStrip (δ : ℝ) : Set ℂ :=
  {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.im ≤ δ}

variable {g G : ℂ → ℂ} {δ a C : ℝ}

/-- A continuous function that decays along the half strip is integrable over its horizontal
lines. -/
theorem integrableOn_upperHalfStrip (ha : 0 < a)
    (hg : ∀ z ∈ upperHalfStrip δ, DifferentiableAt ℂ g z)
    (hC : ∀ z ∈ upperHalfStrip δ, ‖g z‖ ≤ C * Real.exp (-a * z.re)) {y : ℝ} (hy : y ∈ Icc 0 δ) :
    IntegrableOn (fun x : ℝ => g (x + y * I)) (Ioi 0) := by
  have hz : ∀ x : ℝ, 0 ≤ x → (x + y * I : ℂ) ∈ upperHalfStrip δ := fun x hx => by
    simpa [upperHalfStrip] using ⟨hx, hy.1, hy.2⟩
  refine ((exp_neg_integrableOn_Ioi 0 ha).const_mul C).mono' ?_
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
  · refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
    exact (ContinuousAt.comp (f := fun x : ℝ => (x + y * I : ℂ))
      (hg _ (hz x (le_of_lt hx))).continuousAt (by fun_prop)).continuousWithinAt
  · simpa using hC _ (hz x (le_of_lt hx))

/-- The integral over the lower edge of a half strip is that over the two other edges. -/
theorem integral_Ioi_eq_of_upperHalfStrip (hδ : 0 ≤ δ) (ha : 0 < a)
    (hg : ∀ z ∈ upperHalfStrip δ, DifferentiableAt ℂ g z)
    (hC : ∀ z ∈ upperHalfStrip δ, ‖g z‖ ≤ C * Real.exp (-a * z.re)) :
    ∫ x in Ioi (0 : ℝ), g x =
      (∫ x in Ioi (0 : ℝ), g (x + δ * I)) + I * ∫ y in (0 : ℝ)..δ, g (y * I) := by
  have h0 := integrableOn_upperHalfStrip ha hg hC (y := 0) ⟨le_rfl, hδ⟩
  have h1 := integrableOn_upperHalfStrip ha hg hC (y := δ) ⟨hδ, le_rfl⟩
  simp only [ofReal_zero, zero_mul, add_zero] at h0
  have t0 := intervalIntegral_tendsto_integral_Ioi 0 h0 tendsto_id
  have t1 := intervalIntegral_tendsto_integral_Ioi 0 h1 tendsto_id
  have hrect : ∀ R : ℝ, 0 ≤ R → (∫ x in (0 : ℝ)..R, g x) - (∫ x in (0 : ℝ)..R, g (x + δ * I)) -
      I * (∫ y in (0 : ℝ)..δ, g (y * I)) = -(I * ∫ y in (0 : ℝ)..δ, g (R + y * I)) := by
    intro R hR
    have h := integral_boundary_rect_eq_zero_of_differentiableOn g 0 (R + δ * I) fun z hz => by
      have hz' : (0 ≤ z.re ∧ z.re ≤ R) ∧ 0 ≤ z.im ∧ z.im ≤ δ := by
        simpa [mem_reProdIm, uIcc_of_le, hR, hδ] using hz
      exact (hg z ⟨hz'.1.1, hz'.2⟩).differentiableWithinAt
    simp only [zero_re, zero_im, ofReal_zero, zero_mul, add_zero, zero_add, add_re, ofReal_re,
      mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_im, mul_im,
      smul_eq_mul] at h
    linear_combination h
  have hv : Tendsto (fun R : ℝ => -(I * ∫ y in (0 : ℝ)..δ, g (R + y * I))) atTop (𝓝 0) := by
    have hb : Tendsto (fun R : ℝ => C * Real.exp (-a * R) * |δ - 0|) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha))).const_mul C
      simpa using this.mul_const |δ - 0|
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop 0] with R hR
    rw [norm_neg, norm_mul, norm_I, one_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    rw [uIoc_of_le hδ] at hy
    simpa using hC (R + y * I) (by simpa [upperHalfStrip] using ⟨hR, hy.1.le, hy.2⟩)
  have hlim := (t0.sub t1).sub_const (I * ∫ y in (0 : ℝ)..δ, g (y * I))
  have := tendsto_nhds_unique (hlim.congr' ((eventually_ge_atTop 0).mono fun R hR => hrect R hR)) hv
  linear_combination this

/-- If a family of functions on a half strip, each decaying along it, has a common bound that decays
on the upper edge, its integrals over the lower edge tend to that of the limit over the two other
edges. -/
theorem tendsto_integral_Ioi_of_upperHalfStrip {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → ℂ → ℂ} {s : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (hf : ∀ᶠ i in l, (∀ z ∈ upperHalfStrip δ, DifferentiableAt ℂ (f i) z) ∧ ∃ a > 0,
      ∀ z ∈ upperHalfStrip δ, ‖f i z‖ ≤ C * Real.exp (-((s * z.im + a) * z.re)))
    (hG : ∀ z ∈ upperHalfStrip δ, Tendsto (fun i => f i z) l (𝓝 (G z))) :
    Tendsto (fun i => ∫ x in Ioi (0 : ℝ), f i x) l
      (𝓝 ((∫ x in Ioi (0 : ℝ), G (x + δ * I)) + I * ∫ y in (0 : ℝ)..δ, G (y * I))) := by
  have hz : ∀ x y : ℝ, 0 ≤ x → y ∈ Icc 0 δ → (x + y * I : ℂ) ∈ upperHalfStrip δ :=
    fun x y hx hy => by
    simpa [upperHalfStrip] using ⟨hx, hy.1, hy.2⟩
  have hz0 : ∀ y ∈ Icc 0 δ, (y * I : ℂ) ∈ upperHalfStrip δ := fun y hy => by
    simpa using hz 0 y le_rfl hy
  refine Tendsto.congr' (f₁ := fun i =>
    (∫ x in Ioi (0 : ℝ), f i (x + δ * I)) + I * ∫ y in (0 : ℝ)..δ, f i (y * I)) ?_ ?_
  · filter_upwards [hf] with i ⟨hd, a, ha, hC⟩
    refine (integral_Ioi_eq_of_upperHalfStrip (C := C) hδ.le ha hd fun z hz =>
      (hC z hz).trans ?_).symm
    have hC0 : 0 ≤ C := by
      simpa using (norm_nonneg _).trans (hC 0 (by simp [upperHalfStrip, hδ.le]))
    gcongr
    rw [neg_mul]
    gcongr
    · exact hz.1
    · linarith [mul_nonneg hs.le hz.2.1]
  refine Tendsto.add ?_ (Tendsto.const_mul I ?_)
  · refine tendsto_integral_filter_of_dominated_convergence
      (fun x => C * Real.exp (-(s * δ) * x)) ?_ ?_
      ((exp_neg_integrableOn_Ioi 0 (mul_pos hs hδ)).const_mul C)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
        hG _ (hz x δ (le_of_lt hx) ⟨hδ.le, le_rfl⟩))
    · filter_upwards [hf] with i ⟨hd, _⟩
      refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
      exact (ContinuousAt.comp (f := fun x : ℝ => (x + δ * I : ℂ))
        (hd _ (hz x δ (le_of_lt hx) ⟨hδ.le, le_rfl⟩)).continuousAt
          (by fun_prop)).continuousWithinAt
    · filter_upwards [hf] with i ⟨_, a, ha, hC⟩
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
      have hC0 : 0 ≤ C := by
        simpa using (norm_nonneg _).trans (hC 0 (by simp [upperHalfStrip, hδ.le]))
      refine (hC _ (hz x δ (le_of_lt hx) ⟨hδ.le, le_rfl⟩)).trans ?_
      have hx : 0 < x := hx
      gcongr
      simp
      nlinarith [mul_pos ha hx]
  · refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
      intervalIntegrable_const (.of_forall fun y hy => ?_)
    · filter_upwards [hf] with i ⟨hd, _⟩
      rw [uIoc_of_le hδ.le]
      refine ContinuousOn.aestronglyMeasurable (fun y hy => ?_) measurableSet_Ioc
      exact (ContinuousAt.comp (f := fun y : ℝ => (y * I : ℂ))
        (hd _ (hz0 y ⟨hy.1.le, hy.2⟩)).continuousAt (by fun_prop)).continuousWithinAt
    · filter_upwards [hf] with i ⟨_, a, ha, hC⟩
      refine .of_forall fun y hy => ?_
      rw [uIoc_of_le hδ.le] at hy
      simpa using hC _ (hz0 y ⟨hy.1.le, hy.2⟩)
    · rw [uIoc_of_le hδ.le] at hy
      exact hG _ (hz0 y ⟨hy.1.le, hy.2⟩)

/-- **A limit that is a Fresnel integral.**  If a family of functions on a half strip, each decaying
along it and with a common bound that decays on the upper edge, tends to `c exp (πitz²)`, its
integrals over the lower edge tend to `c (i/t)^(1/2) / 2`. -/
theorem tendsto_integral_Ioi_fresnel {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → ℂ → ℂ} {s t : ℝ} {c : ℂ} (hδ : 0 < δ) (hs : 0 < s) (ht : 0 < t)
    (hf : ∀ᶠ i in l, (∀ z ∈ upperHalfStrip δ, DifferentiableAt ℂ (f i) z) ∧ ∃ a > 0,
      ∀ z ∈ upperHalfStrip δ, ‖f i z‖ ≤ C * Real.exp (-((s * z.im + a) * z.re)))
    (hG : ∀ z ∈ upperHalfStrip δ, Tendsto (fun i => f i z) l (𝓝 (c * exp (π * I * t * z ^ 2)))) :
    Tendsto (fun i => ∫ x in Ioi (0 : ℝ), f i x) l (𝓝 (c * ((I / t) ^ (1 / 2 : ℂ) / 2))) := by
  have h1 := tendsto_integral_Ioi_of_upperHalfStrip hδ hs hf hG
  set F : ℝ → ℂ → ℂ := fun ε z => c * exp (-(π * (ε - I * t)) * z ^ 2) with hF
  have h2 := tendsto_integral_Ioi_of_upperHalfStrip (l := 𝓝[>] (0 : ℝ)) (f := F) (s := 2 * π * t)
    (C := ‖c‖ * Real.exp (π * (δ ^ 2 + 1))) (G := fun z => c * exp (π * I * t * z ^ 2)) hδ
    (by positivity) ?_ fun z _ => ?_
  · have h3 : Tendsto (fun ε : ℝ => ∫ x in Ioi (0 : ℝ), F ε x) (𝓝[>] 0)
        (𝓝 (c * ((I / t) ^ (1 / 2 : ℂ) / 2))) := by
      have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
      have hq : Tendsto (fun ε : ℝ => (π : ℂ) / (π * (ε - I * t))) (𝓝[>] 0) (𝓝 (I / t)) := by
        have hc : ContinuousAt (fun ε : ℝ => (π : ℂ) / (π * (ε - I * t))) 0 :=
          ContinuousAt.div (by fun_prop) (by fun_prop)
            (by simp [Real.pi_ne_zero, ht', I_ne_zero])
        have h0 : (π : ℂ) / (π * ((0 : ℝ) - I * t)) = I / t := by
          have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
          rw [ofReal_zero, zero_sub]
          field_simp
          simp
        exact h0 ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
      refine (((hq.cpow tendsto_const_nhds (Or.inr ?_)).div_const 2).const_mul c).congr' ?_
      · simp [div_im, ht.ne']
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        rw [hF, integral_const_mul, integral_gaussian_complex_Ioi]
        simpa using mul_pos Real.pi_pos hε
    rwa [tendsto_nhds_unique h2 h3] at h1
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with ε hε hε1
    refine ⟨fun z _ => by fun_prop, 2 * π * ε, mul_pos Real.two_pi_pos hε, fun z hz => ?_⟩
    have hε : 0 < ε := hε
    have hε1 : ε < 1 := hε1
    obtain ⟨hx, hy, hy'⟩ := hz
    rw [norm_mul, norm_exp, mul_assoc, ← Real.exp_add]
    gcongr
    have e : (-(π * (ε - I * t)) * z ^ 2).re =
        -π * (ε * (z.re ^ 2 - z.im ^ 2) + 2 * t * (z.re * z.im)) := by
      simp [pow_two]
      ring
    rw [e]
    have h3 : ε * (2 * z.re - z.re ^ 2) ≤ 1 := by nlinarith [sq_nonneg (z.re - 1)]
    have h4 : ε * z.im ^ 2 ≤ δ ^ 2 := by nlinarith [sq_nonneg z.im]
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left (add_le_add h3 h4) Real.pi_pos.le]
  · have hc : Continuous fun ε : ℝ => F ε z := by simp only [hF]; fun_prop
    refine (hc.tendsto' 0 _ ?_).mono_left nhdsWithin_le_nhds
    simp only [hF, ofReal_zero]
    ring_nf

section Parseval

variable {f g F G : ℝ → ℂ}

/-- Parseval's formula for a Gaussian kernel. -/
theorem integral_mul_exp_gaussian {w : ℂ} (hw : 0 < w.re) (hf : Integrable f) (hg : Integrable g)
    (hF : ∀ ν : ℝ, ∫ u : ℝ, exp (-(2 * π * I * ν * u)) * f u = F ν)
    (hG : ∀ ν : ℝ, ∫ v : ℝ, exp (2 * π * I * ν * v) * g v = G ν) :
    ∫ ν : ℝ, F ν * G ν * exp (-(π * w) * ν ^ 2) = (1 / w) ^ (1 / 2 : ℂ) *
      ∫ p : ℝ × ℝ, f p.1 * g p.2 * exp (-(π * (p.1 - p.2) ^ 2 / w)) ∂(volume.prod volume) := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hπw : 0 < ((π : ℂ) * w).re := by simpa using mul_pos Real.pi_pos hw
  have hi : Integrable (fun q : ℝ × ℝ × ℝ => exp (-(2 * π * I * q.1 * (q.2.1 - q.2.2))) *
      (exp (-(π * w) * q.1 ^ 2) * (f q.2.1 * g q.2.2))) (volume.prod (volume.prod volume)) := by
    refine (((integrable_cexp_neg_mul_sq hπw).mul_prod (hf.mul_prod hg)).norm).mono' ?_
      (.of_forall fun q => ?_)
    · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
        ((integrable_cexp_neg_mul_sq hπw).mul_prod (hf.mul_prod hg)).1
    · rw [norm_mul, show -(2 * π * I * (q.1 : ℂ) * (q.2.1 - q.2.2)) =
        ((-(2 * π * q.1 * (q.2.1 - q.2.2)) : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, one_mul]
  calc ∫ ν : ℝ, F ν * G ν * exp (-(π * w) * ν ^ 2)
      = ∫ ν : ℝ, ∫ p : ℝ × ℝ, exp (-(2 * π * I * ν * (p.1 - p.2))) *
          (exp (-(π * w) * ν ^ 2) * (f p.1 * g p.2)) ∂(volume.prod volume) := by
        refine integral_congr_ae (.of_forall fun ν => ?_)
        simp only
        rw [← hF, ← hG, ← integral_prod_mul, ← integral_mul_const]
        refine integral_congr_ae (.of_forall fun p => ?_)
        simp only
        rw [show -(2 * π * I * (ν : ℂ) * (p.1 - p.2)) =
          -(2 * π * I * ν * p.1) + 2 * π * I * ν * p.2 by ring, exp_add]
        ring
    _ = ∫ p : ℝ × ℝ, (∫ ν : ℝ, exp (-(2 * π * I * ν * (p.1 - p.2))) *
          (exp (-(π * w) * ν ^ 2) * (f p.1 * g p.2))) ∂(volume.prod volume) :=
        integral_integral_swap hi
    _ = _ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun p => ?_)
        have h := fourierIntegral_gaussian hπw (-(2 * π * (p.1 - p.2)))
        simp only
        rw [show (π : ℂ) / (π * w) = 1 / w by field_simp,
          show -(-(2 * π * ((p.1 : ℂ) - p.2))) ^ 2 / (4 * (π * w)) =
            -(π * (p.1 - p.2) ^ 2 / w) by field_simp; ring] at h
        rw [mul_left_comm, ← h, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun ν => ?_)
        simp only
        rw [show I * -(2 * π * ((p.1 : ℂ) - p.2)) * ν = -(2 * π * I * ν * (p.1 - p.2)) by ring]
        ring

/-- **Parseval's formula for the kernel `exp (-πit(u - v)²)`.** -/
theorem integral_mul_exp_fresnel {t : ℝ} (ht : 0 < t) (hf : Integrable f) (hg : Integrable g)
    (hF : ∀ ν : ℝ, ∫ u : ℝ, exp (-(2 * π * I * ν * u)) * f u = F ν)
    (hG : ∀ ν : ℝ, ∫ v : ℝ, exp (2 * π * I * ν * v) * g v = G ν)
    (hFG : Integrable fun ν => F ν * G ν) :
    ∫ ν : ℝ, F ν * G ν * exp (π * I * ν ^ 2 / t) = (I * t) ^ (1 / 2 : ℂ) *
      ∫ p : ℝ × ℝ, f p.1 * g p.2 * exp (-(π * I * t * (p.1 - p.2) ^ 2))
        ∂(volume.prod volume) := by
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  set w : ℝ → ℂ := fun ε => ε - I / t with hw
  have hwc : Continuous w := by fun_prop
  have hw0 : ∀ ε, w ε ≠ 0 := fun ε h => by
    have := congrArg im h
    simp [hw, ht.ne'] at this
  have hinv : Tendsto (fun ε => 1 / w ε) (𝓝[>] 0) (𝓝 (I * t)) := by
    have h0 : 1 / w 0 = I * t := by
      simp only [hw, ofReal_zero, zero_sub]
      field_simp
      simp
    exact h0 ▸ ((continuous_const.div hwc hw0).tendsto 0).mono_left nhdsWithin_le_nhds
  have hre : ∀ ε > 0, 0 < (w ε).re := fun ε hε => by simpa [hw] using hε
  refine tendsto_nhds_unique (f := fun ε => ∫ ν : ℝ, F ν * G ν * exp (-(π * w ε) * ν ^ 2))
    (l := 𝓝[>] (0 : ℝ)) ?_ ?_
  · refine tendsto_integral_filter_of_dominated_convergence (fun ν => ‖F ν * G ν‖)
      (.of_forall fun ε => hFG.1.mul (by fun_prop)) ?_ hFG.norm (.of_forall fun ν => ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine .of_forall fun ν => ?_
      rw [norm_mul, norm_exp]
      refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
      have := mul_nonneg (mul_pos Real.pi_pos (hre ε hε)).le (sq_nonneg ν)
      simpa [pow_two, mul_assoc] using this
    · have hc : Continuous fun ε : ℝ => F ν * G ν * exp (-(π * w ε) * ν ^ 2) := by fun_prop
      refine (hc.tendsto' 0 _ ?_).mono_left nhdsWithin_le_nhds
      simp only [hw, ofReal_zero]
      ring_nf
  · refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun ε hε =>
      (integral_mul_exp_gaussian (hre ε hε) hf hg hF hG).symm) ?_
    refine (hinv.cpow tendsto_const_nhds (Or.inr (by simp [ht.ne']))).mul ?_
    have hfg := hf.mul_prod hg
    refine tendsto_integral_filter_of_dominated_convergence (fun p => ‖f p.1 * g p.2‖)
      (.of_forall fun ε => hfg.1.mul (by fun_prop)) ?_ hfg.norm (.of_forall fun p => ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine .of_forall fun p => ?_
      rw [norm_mul, norm_exp]
      refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
      have h1 : 0 ≤ (w ε)⁻¹.re := by
        rw [inv_re]
        exact div_nonneg (hre ε hε).le (normSq_nonneg _)
      have h2 : (-(π * ((p.1 : ℂ) - p.2) ^ 2 / w ε)).re =
          -(π * (p.1 - p.2) ^ 2 * (w ε)⁻¹.re) := by
        rw [div_eq_mul_inv, show (π : ℂ) * ((p.1 : ℂ) - p.2) ^ 2 =
          ((π * (p.1 - p.2) ^ 2 : ℝ) : ℂ) by push_cast; ring, neg_re, re_ofReal_mul]
      rw [h2]
      exact neg_nonpos.2 (mul_nonneg (by positivity) h1)
    · have h := (((hinv.const_mul (π * ((p.1 : ℂ) - p.2) ^ 2)).neg).cexp).const_mul
        (f p.1 * g p.2)
      refine (h.congr fun ε => by rw [mul_one_div]).trans (le_of_eq ?_)
      congr 3
      ring

end Parseval

end FurtherNotions.TrefoilComplement
