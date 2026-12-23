/-
Plancherel's theorem for paths in a real Hilbert space, and a lower bound for `d/dt + D + B`.
-/
import Canon.Lemmas.FloerAnalysis.LP.HalfSpaceProjection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ClearWeights
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# The lower bound for `d/dt + D + B` in the mean

Let `D` be a diagonal operator on a real Hilbert space and `B` a bounded one.  On paths with compact
support the operator `d/dt + D + B` is as large in the mean as `D + B + i ω` is in the worst case,
`ω` a frequency, by Plancherel's theorem.

## Main definitions

* `FurtherProofs.InstantonKnot.fourierRe`, `FurtherProofs.InstantonKnot.fourierIm`: the Fourier
  transform of a path, as a pair of paths.

## Main results

* `FurtherProofs.InstantonKnot.lintegral_fourier`: Plancherel's theorem.
* `FurtherProofs.InstantonKnot.IsClear.mul_integral_norm_sq_le`: the lower bound.
-/

open MeasureTheory Set Filter Topology FourierTransform Real
open FarTopology.InstantonClosed.Cylinder
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The real part of the Fourier transform of a path in a real Hilbert space. -/
def fourierRe (v : ℝ → H) (ω : ℝ) : H :=
  ∫ t, cos (-2 * π * t * ω) • v t

/-- The imaginary part of the Fourier transform of a path in a real Hilbert space. -/
def fourierIm (v : ℝ → H) (ω : ℝ) : H :=
  ∫ t, sin (-2 * π * t * ω) • v t

variable [CompleteSpace H]

/-- The Fourier transform of a coefficient. -/
theorem fourier_inner {v : ℝ → H} (hv : Integrable v) (u : H) (ω : ℝ) :
    𝓕 (fun t => (⟪u, v t⟫ : ℂ)) ω = ⟪u, fourierRe v ω⟫ + ⟪u, fourierIm v ω⟫ * Complex.I := by
  have h1 : Integrable fun t => cos (-2 * π * t * ω) • v t :=
    hv.bdd_smul 1 (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all _ fun t => abs_cos_le_one _)
  have h2 : Integrable fun t => sin (-2 * π * t * ω) • v t :=
    hv.bdd_smul 1 (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all _ fun t => abs_sin_le_one _)
  have h3 : Integrable fun t => (⟪u, cos (-2 * π * t * ω) • v t⟫ : ℂ) := (h1.const_inner u).ofReal
  have h4 : Integrable fun t => (⟪u, sin (-2 * π * t * ω) • v t⟫ : ℂ) * Complex.I :=
    (h2.const_inner u).ofReal.mul_const _
  rw [Real.fourier_real_eq_integral_exp_smul, fourierRe, fourierIm,
    ← integral_inner h1, ← integral_inner h2,
    ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
    ← integral_add h3 h4]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  beta_reduce
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, inner_smul_right,
    inner_smul_right, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

/-- **Plancherel's theorem** for paths in a real Hilbert space. -/
theorem lintegral_fourier (b : HilbertBasis ι ℝ H) [Countable ι] {v : ℝ → H} (hv : Continuous v)
    (hs : HasCompactSupport v) :
    ∫⁻ ω, ENNReal.ofReal (‖fourierRe v ω‖ ^ 2 + ‖fourierIm v ω‖ ^ 2) =
      ∫⁻ t, ENNReal.ofReal (‖v t‖ ^ 2) := by
  have hvi : Integrable v := hv.integrable_of_hasCompactSupport hs
  have hb (x : H) : HasSum (fun k => ⟪b k, x⟫ ^ 2) (‖x‖ ^ 2) := by
    have h1 : (fun k => ⟪b k, x⟫ ^ 2) = fun k => ⟪x, b k⟫ * ⟪b k, x⟫ := funext fun k => by
      rw [real_inner_comm x, sq]
    rw [h1, ← real_inner_self_eq_norm_sq]
    exact b.hasSum_inner_mul_inner x x
  have h0 (k : ι) (ω : ℝ) : ⟪b k, fourierRe v ω⟫ ^ 2 + ⟪b k, fourierIm v ω⟫ ^ 2 =
      ‖𝓕 (fun t => (⟪b k, v t⟫ : ℂ)) ω‖ ^ 2 := by
    rw [fourier_inner hvi, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hc (k : ι) : Continuous fun t => (⟪b k, v t⟫ : ℂ) := by fun_prop
  have hcs (k : ι) : HasCompactSupport fun t => (⟪b k, v t⟫ : ℂ) :=
    hs.comp_left (g := fun x => (⟪b k, x⟫ : ℂ)) (by simp)
  have hci (k : ι) : Integrable fun t => (⟪b k, v t⟫ : ℂ) :=
    (hc k).integrable_of_hasCompactSupport (hcs k)
  have h1 (k : ι) : ∫⁻ ω, ENNReal.ofReal (⟪b k, fourierRe v ω⟫ ^ 2 + ⟪b k, fourierIm v ω⟫ ^ 2) =
      ∫⁻ t, ENNReal.ofReal (⟪b k, v t⟫ ^ 2) := by
    have h := congrArg (· ^ ((2 : NNReal) : ℝ))
      (FloerAnalysis.eLpNorm_two_fourier (hci k) ((hc k).memLp_of_hasCompactSupport (hcs k)))
    have e1 := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := 𝓕 fun t => (⟪b k, v t⟫ : ℂ))
      (p := 2) two_ne_zero
    have e2 := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := fun t => (⟪b k, v t⟫ : ℂ))
      (p := 2) two_ne_zero
    have hz (z : ℂ) : ‖z‖ₑ ^ ((2 : NNReal) : ℝ) = ENNReal.ofReal (‖z‖ ^ 2) := by
      rw [← ofReal_norm, NNReal.coe_ofNat, ENNReal.rpow_ofNat, ENNReal.ofReal_pow (norm_nonneg _)]
    simp only [hz] at e1 e2
    simp only [h0]
    refine (e1.symm.trans (h.trans e2)).trans ?_
    simp
  have h2 (x : H) : ENNReal.ofReal (‖x‖ ^ 2) = ∑' k, ENNReal.ofReal (⟪b k, x⟫ ^ 2) := by
    rw [← (hb x).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg _) (hb x).summable]
  have h3 (x y : H) : ENNReal.ofReal (‖x‖ ^ 2 + ‖y‖ ^ 2) =
      ∑' k, ENNReal.ofReal (⟪b k, x⟫ ^ 2 + ⟪b k, y⟫ ^ 2) := by
    have h := (hb x).add (hb y)
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) h.summable]
  simp only [h2, h3]
  rw [lintegral_tsum fun k => ?_, lintegral_tsum fun k => ?_]
  · exact tsum_congr h1
  · exact (by fun_prop : Continuous fun t => ⟪b k, v t⟫ ^ 2).measurable.ennreal_ofReal.aemeasurable
  · simp only [h0]
    exact ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
      (hci k)).norm.pow 2).measurable.ennreal_ofReal.aemeasurable

variable {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {B : H →L[ℝ] H} {c : ℝ} {f v : ℝ → H}

omit [CompleteSpace H] in
/-- Where a path vanishes, so does the right hand side of its equation. -/
theorem hasCompactSupport_of_isSolution (h : IsSolution b lam (fun t => f t - B (v t)) v)
    (hs : HasCompactSupport v) : HasCompactSupport f :=
  .intro hs.isCompact fun t ht => eq_of_forall_inner_basis (b := b) fun k => by
    have h1 := notMem_tsupport_iff_eventuallyEq.1 ht
    have h2 := (h k t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (h1.mono fun s hs => by beta_reduce; rw [hs, Pi.zero_apply, inner_zero_right]))
    simpa [h1.eq_of_nhds] using h2

private theorem integral_smul_sub {φ : ℝ → ℝ} (hφ : Continuous φ) (hf : Continuous f)
    (hfs : HasCompactSupport f) (hv : Continuous v) (hvs : HasCompactSupport v) (A : H →L[ℝ] H) :
    ∫ t, φ t • (f t - A (v t)) = (∫ t, φ t • f t) - A (∫ t, φ t • v t) := by
  have h1 : Integrable fun t => φ t • f t :=
    (hφ.smul hf).integrable_of_hasCompactSupport hfs.smul_left
  have h2 : Integrable fun t => φ t • v t :=
    (hφ.smul hv).integrable_of_hasCompactSupport hvs.smul_left
  rw [← A.integral_comp_comm h2, ← integral_sub h1 (A.integrable_comp h2)]
  simp only [smul_sub, map_smul]

private theorem inner_fourier (hs : IsSolution b lam (fun t => f t - B (v t)) v) (hf : Continuous f)
    (hfs : HasCompactSupport f) (hv : Continuous v) (hvs : HasCompactSupport v) (k : ι) (ω : ℝ) :
    ⟪b k, fourierRe f ω - B (fourierRe v ω)⟫ - lam k * ⟪b k, fourierRe v ω⟫ =
        -(2 * π * ω * ⟪b k, fourierIm v ω⟫) ∧
      ⟪b k, fourierIm f ω - B (fourierIm v ω)⟫ - lam k * ⟪b k, fourierIm v ω⟫ =
        2 * π * ω * ⟪b k, fourierRe v ω⟫ := by
  set A : H →L[ℝ] H := B + lam k • ContinuousLinearMap.id ℝ H with hA
  have hw : Continuous fun t => f t - A (v t) := by fun_prop
  have hws : HasCompactSupport fun t => f t - A (v t) :=
    .intro (hfs.isCompact.union hvs.isCompact) fun t ht => by
      rw [image_eq_zero_of_notMem_tsupport fun h => ht (.inl h),
        image_eq_zero_of_notMem_tsupport fun h => ht (.inr h), map_zero, sub_zero]
  have hwi := hw.integrable_of_hasCompactSupport (μ := volume) hws
  have hvi := hv.integrable_of_hasCompactSupport (μ := volume) hvs
  have h1 (t : ℝ) : HasDerivAt (fun t => (⟪b k, v t⟫ : ℂ)) (⟪b k, f t - A (v t)⟫ : ℂ) t := by
    refine HasDerivAt.ofReal_comp ((hs k t).congr_deriv ?_)
    simp [A, inner_sub_right, inner_add_right, inner_smul_right]
    ring
  have h2 : deriv (fun t => (⟪b k, v t⟫ : ℂ)) = fun t => (⟪b k, f t - A (v t)⟫ : ℂ) :=
    funext fun t => (h1 t).deriv
  have h3 := congrFun (Real.fourier_deriv (f := fun t => (⟪b k, v t⟫ : ℂ))
    (hvi.const_inner _).ofReal (fun t => (h1 t).differentiableAt)
    (h2 ▸ (hwi.const_inner _).ofReal)) ω
  rw [h2, fourier_inner hwi, fourier_inner hvi, fourierRe, fourierIm,
    integral_smul_sub (by fun_prop) hf hfs hv hvs, integral_smul_sub (by fun_prop) hf hfs hv hvs,
    ← fourierRe, ← fourierRe, ← fourierIm, ← fourierIm, Complex.ext_iff] at h3
  simp [A, inner_sub_right, inner_add_right, inner_smul_right] at h3
  rw [inner_sub_right, inner_sub_right]
  exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

/-- **The lower bound for `d/dt + D + B`** on paths with compact support, if `D + B` is bounded
below on the imaginary axis. -/
theorem IsClear.mul_integral_norm_sq_le [Countable ι] (h : IsClear b lam B c)
    (hs : IsSolution b lam (fun t => f t - B (v t)) v) (hf : Continuous f) (hv : Continuous v)
    (hvs : HasCompactSupport v) : c ^ 2 * ∫ t, ‖v t‖ ^ 2 ≤ ∫ t, ‖f t‖ ^ 2 := by
  have hfs := hasCompactSupport_of_isSolution hs hvs
  have hi {u : ℝ → H} (hu : Continuous u) (hus : HasCompactSupport u) :
      Integrable fun t => ‖u t‖ ^ 2 :=
    (hu.memLp_of_hasCompactSupport (p := 2) hus).integrable_norm_pow two_ne_zero
  have key (ω : ℝ) : c ^ 2 * (‖fourierRe v ω‖ ^ 2 + ‖fourierIm v ω‖ ^ 2) ≤
      ‖fourierRe f ω‖ ^ 2 + ‖fourierIm f ω‖ ^ 2 := by
    have h1 (k : ι) := inner_fourier hs hf hfs hv hvs k ω
    refine (h (2 * π * ω) (fourierRe v ω) (fourierIm v ω)
      (fourierRe f ω - B (fourierRe v ω) + (2 * π * ω) • fourierIm v ω)
      (fourierIm f ω - B (fourierIm v ω) - (2 * π * ω) • fourierRe v ω) (fun k => ?_)
        fun k => ?_).trans_eq ?_
    · rw [inner_add_right, inner_smul_right]
      linarith [(h1 k).1]
    · rw [inner_sub_right (b k) (fourierIm f ω - _), inner_smul_right]
      linarith [(h1 k).2]
    · congr 3 <;> abel
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun t => sq_nonneg _),
    ENNReal.ofReal_mul (sq_nonneg c),
    ofReal_integral_eq_lintegral_ofReal (hi hv hvs) (ae_of_all _ fun t => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal (hi hf hfs) (ae_of_all _ fun t => sq_nonneg _),
    ← lintegral_fourier b hv hvs, ← lintegral_fourier b hf hfs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg c)]
  exact ENNReal.ofReal_le_ofReal (key ω)

end FurtherProofs.InstantonKnot
