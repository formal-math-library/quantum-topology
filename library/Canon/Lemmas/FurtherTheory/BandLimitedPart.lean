/-
Integrable functions without transform outside a band, and the functions of the weights.
-/
import Canon.Lemmas.Analysis.WeylSystem.Schrodinger
import Canon.Quantum.Lattice.SpectralFlow
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The band-limited part of a filter

An integrable function with all moments and without Fourier transform outside `[-γ, γ]` is almost
everywhere a differentiable function whose derivative is integrable with all moments, of integral
zero and again without transform outside the band: it is the function of tail integrals of minus
that derivative.

* `FurtherTheory.exists_filter_eq_of_bandLimited`: such a function is a function of tail integrals.
* `FurtherTheory.abs_pow_mul_filter_le`: moments of `w` bound its tail integrals.
-/

open MeasureTheory Filter Topology Set
open scoped FourierTransform SchwartzMap Convolution
open Quantum

noncomputable section

namespace FurtherTheory

/-- The transform at angular frequency `ω` is the Fourier transform at `-ω / 2π`. -/
theorem integral_mul_exp_eq_fourier (f : ℝ → ℂ) (ω : ℝ) :
    ∫ t, f t * Complex.exp (Complex.I * ω * t) = 𝓕 f (-ω / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [mul_comm (f t)]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- The function of tail integrals is linear. -/
theorem filter_sub {u v : ℝ → ℝ} (hu : Integrable u) (hv : Integrable v) (t : ℝ) :
    SpectralFlow.filter (fun s => u s - v s) t =
      SpectralFlow.filter u t - SpectralFlow.filter v t := by
  simp only [SpectralFlow.filter]
  split_ifs
  · exact integral_sub hu.integrableOn hv.integrableOn
  · rw [integral_sub hu.integrableOn hv.integrableOn]; ring

/-- The `n`-th moment bounds the tail integrals times `|t| ^ n`. -/
theorem abs_pow_mul_filter_le {w : ℝ → ℝ} (hw : Integrable w) (n : ℕ)
    (hn : Integrable fun s => |s| ^ n * |w s|) (t : ℝ) :
    |t| ^ n * |SpectralFlow.filter w t| ≤ ∫ s, |s| ^ n * |w s| := by
  have key : ∀ S : Set ℝ, MeasurableSet S → (∀ s ∈ S, |t| ≤ |s|) →
      |t| ^ n * |∫ s in S, w s| ≤ ∫ s, |s| ^ n * |w s| := fun S hS hSt =>
    calc |t| ^ n * |∫ s in S, w s| ≤ |t| ^ n * ∫ s in S, |w s| :=
          mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (by positivity)
      _ = ∫ s in S, |t| ^ n * |w s| := (integral_const_mul _ _).symm
      _ ≤ ∫ s in S, |s| ^ n * |w s| := setIntegral_mono_on (hw.abs.const_mul _).integrableOn
          hn.integrableOn hS fun s hs => mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg t) (hSt s hs) n) (abs_nonneg _)
      _ ≤ _ := setIntegral_le_integral hn (.of_forall fun s => by positivity)
  rw [SpectralFlow.filter]
  split_ifs with ht
  · exact key _ measurableSet_Ioi fun s hs => by
      rw [abs_of_nonneg ht, abs_of_nonneg (ht.trans (le_of_lt hs))]; exact le_of_lt hs
  · rw [abs_neg]
    exact key _ measurableSet_Iic fun s hs => by
      rw [mem_Iic] at hs
      rw [not_le] at ht
      rw [abs_of_neg ht, abs_of_neg (hs.trans_lt ht)]
      linarith

/-- The moments of a convolution with a Schwartz function. -/
theorem integrable_pow_mul_convolution {g : ℝ → ℂ} (hg : Integrable g) (φ : 𝓢(ℝ, ℂ)) (n : ℕ)
    (hn : Integrable fun s => |s| ^ n * ‖g s‖) :
    Integrable fun t => |t| ^ n * ‖(g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] φ) t‖ := by
  have hφn : Integrable fun s : ℝ => |s| ^ n * ‖φ s‖ := by
    simpa [Real.norm_eq_abs] using φ.integrable_pow_mul volume n
  have hA :=
    hn.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) (φ.integrable (μ := volume)).norm
  have hB := hg.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hφn
  have hint := ((hA.add hB).const_mul ((2 : ℝ) ^ (n - 1))).integral_prod_left
  have hconv : Integrable (g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] φ) :=
    hg.integrable_convolution _ φ.integrable
  refine Integrable.mono' hint (((continuous_abs.pow n).aestronglyMeasurable).mul
    hconv.aestronglyMeasurable.norm) ?_
  filter_upwards [(hg.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
      (φ.integrable (μ := volume)).norm).prod_right_ae,
    ((hA.add hB).const_mul ((2 : ℝ) ^ (n - 1))).prod_right_ae]
    with t h1 h2
  rw [norm_mul, norm_pow, norm_norm, Real.norm_eq_abs, abs_abs]
  calc |t| ^ n * ‖(g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] φ) t‖
      ≤ |t| ^ n * ∫ s, ‖g s‖ * ‖φ (t - s)‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        simp
    _ = ∫ s, |t| ^ n * (‖g s‖ * ‖φ (t - s)‖) := (integral_const_mul _ _).symm
    _ ≤ _ := by
        refine integral_mono_ae (Integrable.const_mul (by simpa using h1) _) h2
          (.of_forall fun s => ?_)
        simp only [Pi.add_apply, ContinuousLinearMap.mul_apply']
        have hts : |t| ^ n ≤ 2 ^ (n - 1) * (|s| ^ n + |t - s| ^ n) :=
          calc |t| ^ n ≤ (|s| + |t - s|) ^ n := pow_le_pow_left₀ (abs_nonneg t)
                (by simpa using abs_add_le s (t - s)) n
            _ ≤ _ := add_pow_le (abs_nonneg _) (abs_nonneg _) n
        calc |t| ^ n * (‖g s‖ * ‖φ (t - s)‖)
            ≤ 2 ^ (n - 1) * (|s| ^ n + |t - s| ^ n) * (‖g s‖ * ‖φ (t - s)‖) :=
              mul_le_mul_of_nonneg_right hts (by positivity)
          _ = _ := by ring

/-- A convolution with a Schwartz function is differentiated on that function. -/
theorem hasDerivAt_convolution {g : ℝ → ℂ} (hg : Integrable g) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    HasDerivAt (g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] φ)
      ((g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] SchwartzMap.derivCLM ℂ ℂ φ) x) x := by
  set φ' := SchwartzMap.derivCLM ℂ ℂ φ with hφ'
  have hmeas : ∀ (f : 𝓢(ℝ, ℂ)) (y : ℝ), Continuous fun s => f (y - s) := fun f y =>
    f.continuous.comp (continuous_const.sub continuous_id)
  have hint : ∀ (f : 𝓢(ℝ, ℂ)) (y : ℝ), Integrable fun s => g s * f (y - s) := fun f y =>
    hg.mul_bdd (c := SchwartzMap.seminorm ℂ 0 0 f) (hmeas f y).aestronglyMeasurable
      (.of_forall fun s => SchwartzMap.norm_le_seminorm ℂ f _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun y s => g s * φ (y - s))
    (F' := fun y s => g s * φ' (y - s))
    (bound := fun s => ‖g s‖ * SchwartzMap.seminorm ℂ 0 0 φ') (s := univ) univ_mem
    (.of_forall fun y => (hint φ y).aestronglyMeasurable) (hint φ x)
    (hint φ' x).aestronglyMeasurable
    (.of_forall fun s y _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ φ' _) (norm_nonneg _))
    (hg.norm.mul_const _)
    (.of_forall fun s y _ => by
      have h := (φ.hasDerivAt (y - s)).comp_sub_const y s
      rw [← SchwartzMap.derivCLM_apply ℂ] at h
      exact h.const_mul (g s))).2

/-- A function with all moments and without transform outside `[-γ, γ]` is almost everywhere the
function of tail integrals of an integrable function with all moments, of integral zero and without
transform outside the band. -/
theorem exists_filter_eq_of_bandLimited {γ : ℝ} (hγ : 0 < γ) {g : ℝ → ℝ} (hg : Integrable g)
    (hmom : ∀ n : ℕ, Integrable fun s => |s| ^ n * |g s|)
    (h0 : ∀ ω : ℝ, γ ≤ |ω| → ∫ t, (g t : ℂ) * Complex.exp (Complex.I * ω * t) = 0) :
    ∃ h : ℝ → ℝ, Integrable h ∧ (∀ n : ℕ, Integrable fun s => |s| ^ n * |h s|) ∧ ∫ s, h s = 0 ∧
      (∀ ω : ℝ, γ ≤ |ω| → ∫ t, (h t : ℂ) * Complex.exp (Complex.I * ω * t) = 0) ∧
      g =ᵐ[volume] SpectralFlow.filter h := by
  have hπ := Real.pi_pos
  set gc : ℝ → ℂ := fun t => (g t : ℂ) with hgc
  have hgi : Integrable gc := hg.ofReal
  have hgn : ∀ n : ℕ, Integrable fun s => |s| ^ n * ‖gc s‖ := fun n => by simpa [hgc] using hmom n
  -- a Schwartz function whose transform is one on the band
  let B : ContDiffBump (0 : ℝ) :=
    ⟨γ / (2 * Real.pi), γ / (2 * Real.pi) + 1, by positivity, by linarith⟩
  set ρ : 𝓢(ℝ, ℂ) := (B.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp B.contDiff) with hρ
  set φ : 𝓢(ℝ, ℂ) := 𝓕⁻ ρ with hφ
  have hFφ : ∀ ξ, 𝓕 (⇑φ) ξ = (B ξ : ℂ) := fun ξ => by
    rw [← SchwartzMap.fourier_coe, hφ, FourierTransform.fourier_fourierInv_eq]
    rfl
  set φ' := SchwartzMap.derivCLM ℂ ℂ φ
  set G := gc ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] φ with hG
  set D := gc ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] φ' with hD
  have hGi : Integrable G := hgi.integrable_convolution _ φ.integrable
  have hDi : Integrable D := hgi.integrable_convolution _ φ'.integrable
  have hder : ∀ x, HasDerivAt G (D x) x := fun x => hasDerivAt_convolution hgi φ x
  -- outside the band neither has a transform
  have hband : ∀ ξ : ℝ, γ / (2 * Real.pi) ≤ |ξ| → 𝓕 gc ξ = 0 := fun ξ hξ => by
    have := h0 (-(2 * Real.pi * ξ)) (by
      rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      exact (div_le_iff₀' (by positivity)).1 hξ)
    rwa [integral_mul_exp_eq_fourier gc, neg_neg, mul_div_cancel_left₀ _ (by positivity)] at this
  have hFG : ∀ ξ, 𝓕 G ξ = 𝓕 gc ξ := fun ξ => by
    rw [hG, Real.fourier_mul_convolution_eq hgi (φ.integrable (μ := volume)), hFφ]
    rcases le_or_gt (γ / (2 * Real.pi)) |ξ| with h | h
    · rw [hband ξ h, zero_mul]
    · rw [B.one_of_mem_closedBall (by simpa [Metric.mem_closedBall] using h.le)]
      simp
  have hae : ∀ᵐ x, G x = gc x := by
    have h := WeylSystem.ae_eq_zero_of_fourier_eq_zero (hGi.sub hgi) fun ξ => by
      rw [Real.fourier_real_eq]
      simp only [Pi.sub_apply, smul_sub]
      rw [integral_sub, ← Real.fourier_real_eq, ← Real.fourier_real_eq, hFG, sub_self]
      · exact (Real.fourierIntegral_convergent_iff' (L := innerSL ℝ) (w := ξ)).2 hGi |>.congr
          (.of_forall fun s => by
            simp only
            rw [show innerSL ℝ s ξ = s * ξ by show inner ℝ s ξ = s * ξ; simp [mul_comm]])
      · exact (Real.fourierIntegral_convergent_iff' (L := innerSL ℝ) (w := ξ)).2 hgi |>.congr
          (.of_forall fun s => by
            simp only
            rw [show innerSL ℝ s ξ = s * ξ by show inner ℝ s ξ = s * ξ; simp [mul_comm]])
    exact h.mono fun x hx => sub_eq_zero.1 hx
  have hD0 : ∫ x, D x = 0 := integral_eq_zero_of_hasDerivAt_of_integrable hder hDi hGi
  refine ⟨fun t => -(D t).re, hDi.re.neg, fun n => ?_, ?_, fun ω hω => ?_, ?_⟩
  · refine Integrable.mono' (integrable_pow_mul_convolution hgi φ' n (hgn n))
      (((continuous_abs.pow n).aestronglyMeasurable).mul
        hDi.re.neg.aestronglyMeasurable.norm) (.of_forall fun t => ?_)
    rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, abs_abs, abs_neg]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
  · have hr : ∫ x, (D x).re = (∫ x, D x).re := integral_re hDi
    rw [integral_neg, hr, hD0]
    simp
  · have hDω : ∀ ν : ℝ, γ ≤ |ν| → ∫ t, D t * Complex.exp (Complex.I * ν * t) = 0 := fun ν hν => by
      rw [integral_mul_exp_eq_fourier, hD,
        Real.fourier_mul_convolution_eq hgi (φ'.integrable (μ := volume)),
        hband _ (by
          rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          gcongr), zero_mul]
    have hi : ∀ {f : ℝ → ℂ}, Integrable f →
        Integrable fun t : ℝ => f t * Complex.exp (Complex.I * ω * t) := fun hf =>
      hf.mul_bdd (c := 1) (by fun_prop)
        (.of_forall fun t => le_of_eq (by simp [Complex.norm_exp]))
    have hconj : ∫ t, starRingEnd ℂ (D t) * Complex.exp (Complex.I * ω * t) = 0 := by
      apply (starRingEnd ℂ).injective
      rw [← integral_conj]
      have := hDω (-ω) (by rwa [abs_neg])
      rw [show (fun t => starRingEnd ℂ (starRingEnd ℂ (D t) * Complex.exp (Complex.I * ω * t))) =
        fun t => D t * Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * t) by
          funext t; simp [← Complex.exp_conj], this]
      simp
    have e : ∀ t : ℝ, ((-(D t).re : ℝ) : ℂ) * Complex.exp (Complex.I * ω * t) =
        -(1 / 2 : ℂ) * (D t * Complex.exp (Complex.I * ω * t) +
          starRingEnd ℂ (D t) * Complex.exp (Complex.I * ω * t)) := fun t => by
      rw [← add_mul, Complex.add_conj]
      push_cast
      ring
    simp only [e, integral_const_mul]
    have hDc : Integrable fun t => starRingEnd ℂ (D t) :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hDi
    rw [integral_add (hi hDi) (hi hDc), hDω ω hω, hconj]
    simp
  · filter_upwards [hae] with t ht
    have hre : ∀ x, HasDerivAt (fun y => (G y).re) ((D x).re) x := fun x =>
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hder x)
    rw [SpectralFlow.filter]
    split_ifs
    · rw [integral_neg, integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hre x)
        hDi.re.integrableOn (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := t)
          (fun x _ => hre x) hDi.re.integrableOn hGi.re.integrableOn)]
      simp [ht, hgc]
    · rw [integral_neg, neg_neg, integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => hre x)
        hDi.re.integrableOn (tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := t)
          (fun x _ => hre x) hDi.re.integrableOn hGi.re.integrableOn)]
      simp [ht, hgc]

end FurtherTheory
