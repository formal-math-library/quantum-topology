import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Entire vectors of a Weyl family

For unitaries `W v` on a Hilbert space with `W u W v = exp (-i M(u,v)) W (u + v)`, `M` the form of
a real matrix, the vectors whose orbit extends to an entire function of complex arguments form a
dense invariant subspace.  On it the generators satisfy the relation of Heisenberg and their
exponentials those of a quantum torus.

## Main results

* `FurtherTheory.WeylOrbit.contDiff_gaussianIntegral`: Gaussian integrals are entire in the linear
  term.
* `FurtherTheory.WeylOrbit.dense_entireVectors`: the entire vectors are dense.
* `FurtherTheory.WeylOrbit.complexOperator_mul`: the Weyl relations for complex vectors.
* `FurtherTheory.WeylOrbit.sum_filter_complexOperator_eq_zero`: operators of imaginary vectors are
  independent modulo the radical of the form.
* `FurtherTheory.WeylOrbit.complexGenerator_commutator`: the relation of Heisenberg.
* `FurtherTheory.WeylOrbit.inner_complexOperator`: the exponentials of the generators are symmetric.
-/

open MeasureTheory Complex Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory.WeylOrbit

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- A sum of multiples of the coordinates is at most a Gaussian exponent and a constant. -/
theorem sum_mul_abs_le (K : ι → ℝ) (v : ι → ℝ) :
    ∑ i, K i * |v i| ≤ (1 / 2) * ∑ i, v i ^ 2 + ∑ i, K i ^ 2 / 2 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg (|v i| - K i), sq_abs (v i)]

/-- The real Gaussian of half the exponent is integrable. -/
theorem integrable_half_gaussian :
    Integrable fun v : ι → ℝ => Real.exp (-(1 / 2) * ∑ i, v i ^ 2) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sum_add (ι := ι) (b := 1 / 2) (by norm_num)
    0).norm
  refine h.congr (.of_forall fun v => ?_)
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [show (-(1 / 2) * ∑ i, (v i : ℂ) ^ 2 : ℂ) = ((-(1 / 2) * ∑ i, v i ^ 2 : ℝ) : ℂ) by
    push_cast; ring, ← ofReal_exp, norm_real, Real.norm_eq_abs, Real.abs_exp]

/-- The integral of a function against a Gaussian with linear term `c`. -/
def gaussianIntegral (h : (ι → ℝ) → H) (c : ι → ℂ) : H :=
  ∫ v : ι → ℝ, cexp (-1 * ∑ i, (v i : ℂ) ^ 2 + ∑ i, c i * v i) • h v

/-- A function is of *exponential growth* when it is measurable and bounded by an exponential of
the coordinates. -/
def ExponentialGrowth (h : (ι → ℝ) → H) : Prop :=
  AEStronglyMeasurable h ∧ ∃ C K : ℝ, 0 ≤ K ∧ ∀ v, ‖h v‖ ≤ C * Real.exp (K * ∑ i, |v i|)

/-- The product with a coordinate is of exponential growth. -/
theorem ExponentialGrowth.coord_smul {h : (ι → ℝ) → H} (hh : ExponentialGrowth h) (i : ι) :
    ExponentialGrowth fun v => (v i : ℂ) • h v := by
  obtain ⟨hm, C, K, hK, hb⟩ := hh
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb 0)
    simpa using this
  refine ⟨(by fun_prop : Continuous fun v : ι → ℝ => (v i : ℂ)).aestronglyMeasurable.smul hm,
    C, K + 1, by linarith, fun v => ?_⟩
  rw [norm_smul, norm_real, Real.norm_eq_abs]
  calc |v i| * ‖h v‖ ≤ Real.exp (∑ i, |v i|) * (C * Real.exp (K * ∑ i, |v i|)) := by
        refine mul_le_mul ?_ (hb v) (norm_nonneg _) (Real.exp_pos _).le
        exact (Finset.single_le_sum (f := fun i => |v i|) (fun i _ => abs_nonneg _)
          (Finset.mem_univ i)).trans
          ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    _ = C * Real.exp ((K + 1) * ∑ i, |v i|) := by
        rw [add_mul, one_mul, Real.exp_add]
        ring

/-- The Gaussian with its linear term, on a ball of linear terms. -/
theorem norm_gaussian_le (c : ι → ℂ) (R : ℝ) (hc : ∀ i, ‖c i‖ ≤ R) (v : ι → ℝ) :
    ‖cexp (-1 * ∑ i, (v i : ℂ) ^ 2 + ∑ i, c i * v i)‖ ≤
      Real.exp (-∑ i, v i ^ 2 + R * ∑ i, |v i|) := by
  rw [norm_exp, Real.exp_le_exp, add_re]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [show (-1 * ∑ i, (v i : ℂ) ^ 2 : ℂ) = ((-∑ i, v i ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ofReal_re]
  · rw [re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (re_le_norm _).trans ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hc i) (abs_nonneg _)

/-- An exponential times a Gaussian is bounded by half the Gaussian. -/
theorem exp_neg_sum_sq_add_le (K : ℝ) (v : ι → ℝ) :
    Real.exp (-∑ i, v i ^ 2 + K * ∑ i, |v i|) ≤
      Real.exp (∑ _i : ι, K ^ 2 / 2) * Real.exp (-(1 / 2) * ∑ i, v i ^ 2) := by
  rw [← Real.exp_add, Real.exp_le_exp, Finset.mul_sum]
  linarith [sum_mul_abs_le (fun _ => K) v]

/-- A function of exponential growth is integrable against a Gaussian. -/
theorem ExponentialGrowth.integrable {h : (ι → ℝ) → H} (hh : ExponentialGrowth h) (c : ι → ℂ) :
    Integrable fun v : ι → ℝ => cexp (-1 * ∑ i, (v i : ℂ) ^ 2 + ∑ i, c i * v i) • h v := by
  obtain ⟨hm, C, K, hK, hb⟩ := hh
  refine ((integrable_half_gaussian.const_mul (Real.exp (∑ _i : ι, (‖c‖ + K) ^ 2 / 2))).mul_const
    C).mono' ((by fun_prop : Continuous fun v : ι → ℝ =>
      cexp (-1 * ∑ i, (v i : ℂ) ^ 2 + ∑ i, c i * v i)).aestronglyMeasurable.smul hm)
    (.of_forall fun v => ?_)
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb 0)
    simpa using this
  rw [norm_smul]
  calc _ ≤ Real.exp (-∑ i, v i ^ 2 + ‖c‖ * ∑ i, |v i|) * (C * Real.exp (K * ∑ i, |v i|)) :=
        mul_le_mul (norm_gaussian_le c ‖c‖ (norm_le_pi_norm c) v) (hb v) (norm_nonneg _)
          (Real.exp_pos _).le
    _ = Real.exp (-∑ i, v i ^ 2 + (‖c‖ + K) * ∑ i, |v i|) * C := by
        rw [add_mul, ← add_assoc, Real.exp_add _ (K * _)]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_neg_sum_sq_add_le _ v) hC

/-- The derivative of a Gaussian integral in the linear term. -/
theorem hasFDerivAt_gaussianIntegral {h : (ι → ℝ) → H} (hh : ExponentialGrowth h) (c : ι → ℂ) :
    HasFDerivAt (gaussianIntegral h) (∑ i, (ContinuousLinearMap.proj (R := ℂ) i).smulRight
      (gaussianIntegral (fun v => (v i : ℂ) • h v) c)) c := by
  have hh' := hh
  obtain ⟨hm, C, K, hK, hb⟩ := hh'
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb 0)
    simpa using this
  set L : (ι → ℝ) → (ι → ℂ) →L[ℂ] ℂ := fun v =>
    ∑ i, (v i : ℂ) • ContinuousLinearMap.proj (R := ℂ) i with hL
  have hLa : ∀ v (d : ι → ℂ), L v d = ∑ i, d i * v i := fun v d => by
    simp [hL, mul_comm]
  have hLn : ∀ v, ‖L v‖ ≤ ∑ i, |v i| := fun v => by
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => abs_nonneg _)
      fun d => ?_
    rw [hLa, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm d i) (abs_nonneg _)
  have hLc : Continuous L := by fun_prop
  have hg : ∀ c : ι → ℂ, Continuous fun v : ι → ℝ =>
      cexp (-1 * ∑ i, (v i : ℂ) ^ 2 + ∑ i, c i * v i) := fun c => by fun_prop
  have hF' : ∀ c : ι → ℂ, AEStronglyMeasurable fun v : ι → ℝ => (L v).smulRight
      (cexp (-1 * ∑ i, (v i : ℂ) ^ 2 + ∑ i, c i * v i) • h v) := fun c => by
    have h1 := (ContinuousLinearMap.smulRightL ℂ (ι → ℂ) H).continuous₂
    exact h1.comp_aestronglyMeasurable₂ hLc.aestronglyMeasurable
      ((hg c).aestronglyMeasurable.smul hm)
  have hbound : ∀ (v : ι → ℝ) (d : ι → ℂ), ‖d‖ ≤ ‖c‖ + 1 → ‖(L v).smulRight
      (cexp (-1 * ∑ i, (v i : ℂ) ^ 2 + ∑ i, d i * v i) • h v)‖ ≤
        Real.exp (∑ _i : ι, (‖c‖ + 1 + K + 1) ^ 2 / 2) *
          Real.exp (-(1 / 2) * ∑ i, v i ^ 2) * C := fun v d hd => by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul]
    calc _ ≤ Real.exp (∑ i, |v i|) * (Real.exp (-∑ i, v i ^ 2 + (‖c‖ + 1) * ∑ i, |v i|) *
          (C * Real.exp (K * ∑ i, |v i|))) := by
          refine mul_le_mul ((hLn v).trans
            ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
            (mul_le_mul (norm_gaussian_le d _ (fun i => (norm_le_pi_norm d i).trans hd) v) (hb v)
              (norm_nonneg _) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
      _ = Real.exp (-∑ i, v i ^ 2 + (‖c‖ + 1 + K + 1) * ∑ i, |v i|) * C := by
          rw [add_mul (‖c‖ + 1 + K), add_mul (‖c‖ + 1), one_mul, ← add_assoc, ← add_assoc,
            Real.exp_add _ (∑ i, |v i|), Real.exp_add _ (K * _)]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (exp_neg_sum_sq_add_le _ v) hC
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ)
    (μ := (volume : Measure (ι → ℝ)))
    (F := fun (c : ι → ℂ) (v : ι → ℝ) => cexp (-1 * ∑ i, (v i : ℂ) ^ 2 + ∑ i, c i * v i) • h v)
    (F' := fun (c : ι → ℂ) v =>
      (L v).smulRight (cexp (-1 * ∑ i, (v i : ℂ) ^ 2 + ∑ i, c i * v i) • h v))
    (bound := fun v => Real.exp (∑ _i : ι, (‖c‖ + 1 + K + 1) ^ 2 / 2) *
      Real.exp (-(1 / 2) * ∑ i, v i ^ 2) * C)
    (x₀ := c) (Metric.ball_mem_nhds c one_pos)
    (.of_forall fun c => (hg c).aestronglyMeasurable.smul hm) (hh.integrable c) (hF' c) ?_ ?_ ?_
  · refine key.congr_fderiv ?_
    ext d
    have hint : Integrable fun v : ι → ℝ => (L v).smulRight
        (cexp (-1 * ∑ i, (v i : ℂ) ^ 2 + ∑ i, c i * v i) • h v) := by
      refine (((integrable_half_gaussian.const_mul
        (Real.exp (∑ _i : ι, (‖c‖ + 1 + K + 1) ^ 2 / 2))).mul_const C)).mono' (hF' c)
        (.of_forall fun v => hbound v c (by linarith))
    rw [ContinuousLinearMap.integral_apply hint]
    simp only [ContinuousLinearMap.smulRight_apply, hLa, sum_apply, gaussianIntegral,
      ContinuousLinearMap.proj_apply]
    simp only [← integral_smul]
    rw [← integral_finsetSum]
    · refine integral_congr_ae (.of_forall fun v => ?_)
      simp only [smul_smul]
      rw [← Finset.sum_smul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · exact fun i _ => ((hh.coord_smul i).integrable c).smul (d i)
  · refine .of_forall fun v d hd => ?_
    have hd' : ‖d‖ ≤ ‖c‖ + 1 := by
      have := norm_le_norm_add_norm_sub' d c
      have h2 : ‖d - c‖ < 1 := by simpa [dist_eq_norm] using hd
      linarith
    exact hbound v d hd'
  · exact (integrable_half_gaussian.const_mul _).mul_const C
  · refine .of_forall fun v d _ => ?_
    have h1 : HasFDerivAt (fun d : ι → ℂ => -1 * ∑ i, (v i : ℂ) ^ 2 + ∑ i, d i * (v i : ℂ))
        (L v) d := by
      have h2 := ((L v).hasFDerivAt (x := d)).const_add (-1 * ∑ i, (v i : ℂ) ^ 2)
      simpa only [hLa] using h2
    refine (h1.cexp.smul_const (h v)).congr_fderiv ?_
    ext x
    simp [smul_smul, mul_comm]

/-- Gaussian integrals are smooth in the complex linear term. -/
theorem contDiff_gaussianIntegral {h : (ι → ℝ) → H} (hh : ExponentialGrowth h) :
    ContDiff ℂ ∞ (gaussianIntegral h) := by
  refine contDiff_infty.2 fun n => ?_
  induction n generalizing h with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun c =>
      (hasFDerivAt_gaussianIntegral hh c).continuousAt)
  | succ n ih =>
    exact contDiff_succ_iff_hasFDerivAt.2 ⟨_, ContDiff.sum fun i _ =>
      contDiff_const.smulRight (ih (hh.coord_smul i)), hasFDerivAt_gaussianIntegral hh⟩

/-- Entire functions of one variable that agree on the real line are equal. -/
theorem eq_of_forall_ofReal [CompleteSpace H] {f g : ℂ → H} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h : ∀ t : ℝ, f t = g t) : f = g := by
  refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0) (fun z _ => hf.analyticAt z)
    (fun z _ => hg.analyticAt z) ?_
  have h2 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht => ?_⟩
    · exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
    · simpa using ht
  exact h2.frequently (Eventually.of_forall h).frequently

/-- Entire functions of several variables that agree at the real points are equal. -/
theorem eq_of_forall_ofReal_pi [CompleteSpace H] {F G : (ι → ℂ) → H} (hF : Differentiable ℂ F)
    (hG : Differentiable ℂ G) (h : ∀ v : ι → ℝ, F (fun i => v i) = G fun i => v i) : F = G := by
  funext u
  set a : ι → ℂ := fun i => ((u i).re : ℂ) with ha
  set b : ι → ℂ := fun i => ((u i).im : ℂ) with hb
  have hu : u = a + I • b := funext fun i => by
    simp [ha, hb, mul_comm I, re_add_im]
  have hl : Differentiable ℂ fun z : ℂ => a + z • b := by fun_prop
  rw [hu]
  refine congrFun (eq_of_forall_ofReal (hF.comp hl) (hG.comp hl) fun t => ?_) I
  have := h fun i => (u i).re + t * (u i).im
  simpa [ha, hb, Pi.add_def, Function.comp_def] using this

/-- If a combination of real exponentials with coefficients in a vector space vanishes, then so
does the coefficient of each of them. -/
theorem sum_filter_eq_zero {V κ E : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup E]
    [Module ℂ E] [DecidableEq (V →ₗ[ℝ] ℝ)] (φ : κ → V →ₗ[ℝ] ℝ) (s : Finset κ) (y : κ → E)
    (h : ∀ v, ∑ k ∈ s, cexp (φ k v) • y k = 0) {k₀ : κ} (hk₀ : k₀ ∈ s) :
    ∑ k ∈ s with φ k = φ k₀, y k = 0 := by
  let χ : (V →ₗ[ℝ] ℝ) → Multiplicative V →* ℂ := fun ψ =>
    { toFun := fun v => cexp (ψ v.toAdd)
      map_one' := by simp
      map_mul' := fun v w => by simp [Complex.exp_add] }
  have hχ : Function.Injective χ := fun ψ ψ' hψ => LinearMap.ext fun v => by
    have h1 := DFunLike.congr_fun hψ (Multiplicative.ofAdd v)
    have h2 : cexp (ψ v) = cexp (ψ' v) := h1
    rw [← ofReal_exp, ← ofReal_exp, ofReal_inj] at h2
    exact Real.exp_injective h2
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun l => ?_
  refine linearIndependent_iff'.1 ((linearIndependent_monoidHom (Multiplicative V) ℂ).comp χ hχ)
    (s.image φ) (fun ψ => l (∑ k ∈ s with φ k = ψ, y k)) (funext fun v => ?_) _
    (Finset.mem_image_of_mem _ hk₀)
  have h2 := congrArg l (h v.toAdd)
  rw [map_sum, map_zero] at h2
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, map_sum]
  rw [← h2, ← Finset.sum_fiberwise_of_maps_to (t := s.image φ) (g := φ)
    fun k hk => Finset.mem_image_of_mem _ hk]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [map_smul, (Finset.mem_filter.1 hk).2, smul_eq_mul, mul_comm]
  rfl

/-- The bilinear form of a real matrix on complex vectors. -/
def complexForm (M : ι → ι → ℝ) (u v : ι → ℂ) : ℂ := ∑ e, ∑ f, u e * v f * M e f

/-- The function `F` is the extension of the orbit `v ↦ W v x` to an entire function of complex
arguments. -/
structure IsEntireOrbit (W : (ι → ℝ) → H →L[ℂ] H) (x : H) (F : (ι → ℂ) → H) : Prop where
  /-- The extension is smooth in the complex sense. -/
  contDiff : ContDiff ℂ ∞ F
  /-- At the real points it is the orbit. -/
  apply_real : ∀ v : ι → ℝ, F (fun i => v i) = W v x

/-- The vectors whose orbit extends to an entire function. -/
def entireVectors (W : (ι → ℝ) → H →L[ℂ] H) : Submodule ℂ H where
  carrier := {x | ∃ F, IsEntireOrbit W x F}
  add_mem' := fun {x y} ⟨F, hF⟩ ⟨G, hG⟩ => ⟨F + G, hF.contDiff.add hG.contDiff,
    fun v => by simp [hF.apply_real, hG.apply_real]⟩
  zero_mem' := ⟨0, contDiff_const, fun v => by simp⟩
  smul_mem' := fun c x ⟨F, hF⟩ => ⟨c • F, hF.contDiff.const_smul c,
    fun v => by simp [hF.apply_real]⟩

/-- The extended orbit of an entire vector. -/
def extendedOrbit (W : (ι → ℝ) → H →L[ℂ] H) (x : entireVectors W) : (ι → ℂ) → H :=
  x.2.choose

/-- The extended orbit extends the orbit. -/
theorem isEntireOrbit_extendedOrbit (W : (ι → ℝ) → H →L[ℂ] H) (x : entireVectors W) :
    IsEntireOrbit W x (extendedOrbit W x) :=
  x.2.choose_spec

variable [CompleteSpace H] {M : ι → ι → ℝ} {W : (ι → ℝ) → H →L[ℂ] H}

/-- The extension of an orbit is unique. -/
theorem IsEntireOrbit.eq_extendedOrbit {x : entireVectors W} {F : (ι → ℂ) → H}
    (hF : IsEntireOrbit W x F) : extendedOrbit W x = F :=
  eq_of_forall_ofReal_pi ((isEntireOrbit_extendedOrbit W x).contDiff.differentiable (by simp))
    (hF.contDiff.differentiable (by simp)) fun v => by
    rw [(isEntireOrbit_extendedOrbit W x).apply_real, hF.apply_real]

/-- The Weyl relation with a complex vector on the right. -/
theorem apply_extendedOrbit
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (x : entireVectors W) (w : ι → ℝ) (u : ι → ℂ) :
    W w (extendedOrbit W x u) = cexp (-complexForm M (fun i => w i) u * I) •
      extendedOrbit W x ((fun i => (w i : ℂ)) + u) := by
  have hx := isEntireOrbit_extendedOrbit W x
  have hd := hx.contDiff.differentiable (by simp)
  refine congrFun (eq_of_forall_ofReal_pi (F := fun u => W w (extendedOrbit W x u))
    (G := fun u => cexp (-complexForm M (fun i => w i) u * I) •
      extendedOrbit W x ((fun i => (w i : ℂ)) + u)) ((W w).differentiable.comp hd) ?_
      fun v => ?_) u
  · refine Differentiable.smul ?_ (hd.comp (by fun_prop))
    simp only [complexForm]
    fun_prop
  · have h1 := hx.apply_real (w + v)
    have h2 := DFunLike.congr_fun (hW w v) (x : H)
    simp only [mul_apply_eq_comp, smul_apply] at h2
    show W w (extendedOrbit W x fun i => v i) = _
    rw [hx.apply_real, h2, ← h1]
    simp only [complexForm, Pi.add_apply]
    push_cast
    rfl

/-- The values of an extended orbit are entire vectors. -/
theorem isEntireOrbit_apply
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (x : entireVectors W) (u : ι → ℂ) :
    IsEntireOrbit W (extendedOrbit W x u)
      fun w => cexp (-complexForm M w u * I) • extendedOrbit W x (w + u) := by
  have hx := isEntireOrbit_extendedOrbit W x
  refine ⟨ContDiff.smul ?_ (hx.contDiff.comp (by fun_prop)), fun w =>
    (apply_extendedOrbit hW x w u).symm⟩
  simp only [complexForm]
  fun_prop

/-- The operator of a complex vector on the entire vectors: the value of the extended orbit. -/
def complexOperator
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (u : ι → ℂ) : Module.End ℂ (entireVectors W) where
  toFun x := ⟨extendedOrbit W x u, _, isEntireOrbit_apply hW x u⟩
  map_add' x y := Subtype.ext <| congrFun (IsEntireOrbit.eq_extendedOrbit (x := x + y)
    (F := extendedOrbit W x + extendedOrbit W y)
    ⟨(isEntireOrbit_extendedOrbit W x).contDiff.add (isEntireOrbit_extendedOrbit W y).contDiff,
      fun v => by simp [(isEntireOrbit_extendedOrbit W x).apply_real,
          (isEntireOrbit_extendedOrbit W y).apply_real]⟩) u
  map_smul' c x := Subtype.ext <| congrFun (IsEntireOrbit.eq_extendedOrbit (x := c • x)
    (F := c • extendedOrbit W x)
    ⟨(isEntireOrbit_extendedOrbit W x).contDiff.const_smul c, fun v => by
      simp [(isEntireOrbit_extendedOrbit W x).apply_real]⟩) u

/-- The complex operators satisfy the Weyl relations. -/
theorem complexOperator_mul
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (w u : ι → ℂ) : complexOperator hW w * complexOperator hW u =
      cexp (-complexForm M w u * I) • complexOperator hW (w + u) :=
  LinearMap.ext fun x => Subtype.ext <|
    congrFun (IsEntireOrbit.eq_extendedOrbit (x := complexOperator hW u x)
      (isEntireOrbit_apply hW x u)) w

/-- The operator of the vector zero is the identity. -/
theorem complexOperator_zero
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (h0 : W 0 = 1) : complexOperator hW 0 = 1 := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  have h := (isEntireOrbit_extendedOrbit W x).apply_real 0
  rw [h0] at h
  show extendedOrbit W x 0 = x
  simpa [Pi.zero_def] using h

/-- Where the group of a vector consists of phases, the operator of the imaginary vector is the
scalar with the real exponent. -/
theorem complexOperator_eq_smul_one
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    {r : ι → ℝ} {c : ℝ} (h : ∀ t : ℝ, W (t • r) = cexp ((t * c : ℝ) * I) • 1) :
    complexOperator hW (fun e => -I * r e) = cexp c • 1 := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  have hx := isEntireOrbit_extendedOrbit W x
  have h1 : (fun z : ℂ => extendedOrbit W x fun e => z * r e) =
      fun z => cexp (z * c * I) • (x : H) :=
    eq_of_forall_ofReal ((hx.contDiff.differentiable (by simp)).comp (by fun_prop)) (by fun_prop)
      fun t => by
        have h2 := hx.apply_real (t • r)
        rw [h] at h2
        simpa using h2
  refine (congrFun h1 (-I)).trans ?_
  show cexp (-I * c * I) • (x : H) = cexp c • (x : H)
  rw [mul_right_comm, neg_mul, I_mul_I, neg_neg, one_mul]

/-- If a combination of operators of purely imaginary vectors vanishes, then so does its part with
given values of the form. -/
theorem sum_filter_complexOperator_eq_zero [DecidableEq ((ι → ℝ) →ₗ[ℝ] ℝ)]
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (hM : ∀ u : ι → ℝ, ∑ e, ∑ f, u e * u f * M e f = 0) (h0 : W 0 = 1) {κ : Type*} {s : Finset κ}
    {a : κ → ℂ} {k : κ → ι → ℝ} {φ : κ → (ι → ℝ) →ₗ[ℝ] ℝ}
    (hφ : ∀ j v, φ j v = ∑ e, ∑ f, k j e * v f * M e f)
    (h : ∑ j ∈ s, a j • complexOperator hW (fun e => -I * k j e) = 0) {j₀ : κ} (hj₀ : j₀ ∈ s) :
    ∑ j ∈ s with φ j = φ j₀, a j • complexOperator hW (fun e => -I * k j e) = 0 := by
  have hinj : Function.Injective fun j : (ι → ℝ) →ₗ[ℝ] ℝ => (-2 : ℝ) • j :=
    smul_right_injective _ (by norm_num)
  have key := sum_filter_eq_zero (fun j => (-2 : ℝ) • φ j) s
    (fun j => a j • complexOperator hW fun e => -I * k j e) (fun v => ?_) hj₀
  · simpa only [hinj.eq_iff] using key
  have hc : ∀ j, complexOperator hW (fun e => -I * k j e) * complexOperator hW (fun e => v e) =
      cexp (((-2 : ℝ) • φ j) v) •
        (complexOperator hW (fun e => v e) * complexOperator hW fun e => -I * k j e) := fun j => by
    have hswap : ∑ e, ∑ f, v e * k j f * M e f = -φ j v := by
      have h1 := hM (v + k j)
      have h2 : ∀ e f, (v + k j) e * (v + k j) f * M e f = v e * v f * M e f +
          k j e * k j f * M e f + k j e * v f * M e f + v e * k j f * M e f := fun e f => by
        simp only [Pi.add_apply]
        ring
      simp only [h2, Finset.sum_add_distrib, hM, ← hφ] at h1
      linarith
    have h3 : complexForm M (fun e => -I * k j e) (fun e => v e) = -I * φ j v := by
      rw [hφ, complexForm]
      push_cast
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
    have h4 : complexForm M (fun e => (v e : ℂ)) (fun e => -I * k j e) = I * φ j v := by
      have : (φ j v : ℂ) = -((∑ e, ∑ f, v e * k j f * M e f : ℝ) : ℂ) := by rw [hswap]; simp
      rw [this, complexForm]
      push_cast
      simp only [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
    rw [complexOperator_mul, complexOperator_mul, h3, h4, smul_smul, ← Complex.exp_add, add_comm]
    congr 2
    simp only [LinearMap.smul_apply, smul_eq_mul]
    push_cast
    linear_combination (2 * φ j v : ℂ) * I_sq
  have h5 : complexOperator hW (fun e => -v e) * complexOperator hW (fun e => v e) = 1 := by
    have h6 : complexForm M (fun e => -(v e : ℂ)) (fun e => v e) = 0 := by
      have := congrArg (fun r : ℝ => (r : ℂ)) (hM v)
      simp only [complexForm, neg_mul, Finset.sum_neg_distrib]
      push_cast at this
      rw [this, neg_zero]
    have h7 : (fun e => -(v e : ℂ)) + (fun e => (v e : ℂ)) = 0 := by ext; simp
    rw [complexOperator_mul, h6, h7, complexOperator_zero hW h0]
    simp
  have h8 := congrArg (fun A => complexOperator hW (fun e => -v e) *
    (A * complexOperator hW fun e => v e)) h
  simp only [Finset.sum_mul, smul_mul_assoc, hc, Finset.mul_sum, mul_smul_comm, zero_mul,
    mul_zero, ← mul_assoc, h5, one_mul] at h8
  rw [← h8]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

/-- The derivative of an extended orbit at a real point, in terms of the one at the origin. -/
theorem isEntireOrbit_fderiv
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (x : entireVectors W) (b : ι → ℂ) :
    IsEntireOrbit W (fderiv ℂ (extendedOrbit W x) 0 b) fun w =>
      fderiv ℂ (extendedOrbit W x) w b - (complexForm M w b * I) • extendedOrbit W x w := by
  have hx := isEntireOrbit_extendedOrbit W x
  have hd := hx.contDiff.differentiable (by simp)
  refine ⟨?_, fun w => ?_⟩
  · refine ContDiff.sub ((hx.contDiff.fderiv_right (by simp)).clm_apply contDiff_const)
      (ContDiff.smul ?_ hx.contDiff)
    simp only [complexForm]
    fun_prop
  · have hl : ∀ a : ι → ℂ, HasDerivAt (fun z : ℂ => extendedOrbit W x (a + z • b))
        (fderiv ℂ (extendedOrbit W x) a b) 0 := fun a => by
      have h2 : HasDerivAt (fun z : ℂ => a + z • b) b 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const b).const_add a
      have h3 := (hd (a + (0 : ℂ) • b)).hasFDerivAt.comp_hasDerivAt (0 : ℂ) h2
      simpa [Function.comp_def] using h3
    have h1 := (W w).hasFDerivAt.comp_hasDerivAt (0 : ℂ) (hl 0)
    have hform : ∀ z : ℂ, complexForm M (fun i => (w i : ℂ)) (z • b) =
        z * complexForm M (fun i => (w i : ℂ)) b := fun z => by
      simp only [complexForm, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
    have h4 : HasDerivAt (fun z : ℂ => cexp (-complexForm M (fun i => (w i : ℂ)) (z • b) * I))
        (-(complexForm M (fun i => (w i : ℂ)) b * I)) 0 := by
      simp only [hform]
      have h5 := (((hasDerivAt_id (0 : ℂ)).mul_const
        (complexForm M (fun i => (w i : ℂ)) b)).neg.mul_const I).cexp
      simpa using h5
    have h6 := h4.smul (hl fun i => (w i : ℂ))
    refine (HasDerivAt.unique (h1.congr_deriv rfl) ?_).symm
    have h7 : (⇑(W w) ∘ fun z : ℂ => extendedOrbit W x (0 + z • b)) =
        fun z : ℂ => cexp (-complexForm M (fun i => (w i : ℂ)) (z • b) * I) •
          extendedOrbit W x ((fun i => (w i : ℂ)) + z • b) := by
      funext z
      rw [Function.comp_apply, zero_add, apply_extendedOrbit hW]
    rw [h7]
    refine h6.congr_deriv ?_
    simp [complexForm, sub_eq_add_neg]

/-- The generator in a complex direction on the entire vectors: `-i` times the derivative of the
extended orbit. -/
def complexGenerator
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (b : ι → ℂ) : Module.End ℂ (entireVectors W) where
  toFun x := -I • ⟨fderiv ℂ (extendedOrbit W x) 0 b, _, isEntireOrbit_fderiv hW x b⟩
  map_add' x y := by
    have hx := isEntireOrbit_extendedOrbit W x
    have hy := isEntireOrbit_extendedOrbit W y
    have h : extendedOrbit W (x + y) = extendedOrbit W x + extendedOrbit W y :=
      IsEntireOrbit.eq_extendedOrbit ⟨hx.contDiff.add hy.contDiff, fun v => by
        simp [hx.apply_real, hy.apply_real]⟩
    rw [← smul_add]
    congr 1
    refine Subtype.ext ?_
    show fderiv ℂ (extendedOrbit W (x + y)) 0 b = _
    rw [h, fderiv_add (hx.contDiff.differentiable (by simp) 0)
      (hy.contDiff.differentiable (by simp) 0)]
    rfl
  map_smul' c x := by
    have hx := isEntireOrbit_extendedOrbit W x
    have h : extendedOrbit W (c • x) = c • extendedOrbit W x :=
      IsEntireOrbit.eq_extendedOrbit ⟨hx.contDiff.const_smul c, fun v => by
        simp [hx.apply_real]⟩
    rw [RingHom.id_apply, smul_comm c (-I)]
    congr 1
    refine Subtype.ext ?_
    show fderiv ℂ (extendedOrbit W (c • x)) 0 b = _
    rw [h, fderiv_const_smul (hx.contDiff.differentiable (by simp) 0)]
    rfl

/-- The generators satisfy the Heisenberg relation. -/
theorem complexGenerator_commutator
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (h0 : W 0 = 1) (a b : ι → ℂ) :
    complexGenerator hW a * complexGenerator hW b - complexGenerator hW b * complexGenerator hW a =
      ((complexForm M a b - complexForm M b a) * I) • 1 := by
  have key : ∀ (a b : ι → ℂ) (x : entireVectors W),
      ((complexGenerator hW a * complexGenerator hW b) x : H) =
        (complexForm M a b * I) • (x : H) -
          fderiv ℂ (fderiv ℂ (extendedOrbit W x)) 0 a b := fun a b x => by
    have hx := isEntireOrbit_extendedOrbit W x
    have hd := hx.contDiff.differentiable (by simp)
    have h2 := (hx.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
    have h : extendedOrbit W (complexGenerator hW b x) = fun w => -I •
        (fderiv ℂ (extendedOrbit W x) w b - (complexForm M w b * I) • extendedOrbit W x w) := by
      have h1 := isEntireOrbit_fderiv hW x b
      refine IsEntireOrbit.eq_extendedOrbit ⟨h1.contDiff.const_smul (-I), fun v => ?_⟩
      show -I • _ = W v (-I • fderiv ℂ (extendedOrbit W x) 0 b)
      rw [map_smul, ← h1.apply_real]
    have hform : HasFDerivAt (fun w : ι → ℂ => complexForm M w b * I)
        ((∑ e, (∑ f, b f * M e f * I) • ContinuousLinearMap.proj (R := ℂ) e :
          (ι → ℂ) →L[ℂ] ℂ)) 0 := by
      have h3 := (∑ e, (∑ f, b f * M e f * I) • ContinuousLinearMap.proj (R := ℂ) e :
          (ι → ℂ) →L[ℂ] ℂ).hasFDerivAt (x := 0)
      refine h3.congr_of_eventuallyEq (.of_forall fun w => ?_)
      simp only [complexForm, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
    have hF0 : extendedOrbit W x 0 = x := by
      have h4 := hx.apply_real 0
      rw [h0] at h4
      simpa [Pi.zero_def] using h4
    have h5 : HasFDerivAt (fun w => fderiv ℂ (extendedOrbit W x) w b)
        ((fderiv ℂ (fderiv ℂ (extendedOrbit W x)) 0).flip b) 0 := by
      simpa using! (h2 0).hasFDerivAt.clm_apply (hasFDerivAt_const b (0 : ι → ℂ))
    have h6 := ((h5.sub (hform.smul (hd 0).hasFDerivAt)).const_smul (-I)).fderiv
    show -I • fderiv ℂ (extendedOrbit W (complexGenerator hW b x)) 0 a = _
    rw [h]
    refine (congrArg (-I • ·) (DFunLike.congr_fun h6 a)).trans ?_
    have h7 : (∑ e, (∑ f, b f * M e f * I) • ContinuousLinearMap.proj (R := ℂ) e :
        (ι → ℂ) →L[ℂ] ℂ) a = complexForm M a b * I := by
      simp only [complexForm, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
    have h8 : complexForm M 0 b = 0 := by simp [complexForm]
    simp only [smul_apply, sub_apply, ContinuousLinearMap.flip_apply, h8, h7, hF0,
      ContinuousLinearMap.smulRight_apply, zero_mul, zero_smul, zero_add]
    rw [smul_smul, neg_mul_neg, I_mul_I, neg_smul, one_smul, neg_sub]
  refine LinearMap.ext fun x => Subtype.ext ?_
  have hx := isEntireOrbit_extendedOrbit W x
  have hsymm : IsSymmSndFDerivAt ℂ (extendedOrbit W x) 0 :=
    hx.contDiff.contDiffAt.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top)
  rw [LinearMap.sub_apply, Submodule.coe_sub, key, key, hsymm.eq b a]
  simp [sub_mul, sub_smul]

/-- The generator of a real vector is the derivative of its group. -/
theorem hasDerivAt_complexGenerator
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (v : ι → ℝ) (x : entireVectors W) :
    HasDerivAt (fun t : ℝ => W (t • v) (x : H))
      (I • (complexGenerator hW (fun i => v i) x : H)) 0 := by
  have hx := isEntireOrbit_extendedOrbit W x
  have h1 : HasDerivAt (fun t : ℝ => (fun i => ((t * v i : ℝ) : ℂ))) (fun i => (v i : ℂ)) 0 := by
    refine hasDerivAt_pi.2 fun i => ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).ofReal_comp
  have h2 : HasFDerivAt (𝕜 := ℝ) (extendedOrbit W x)
      ((fderiv ℂ (extendedOrbit W x) 0).restrictScalars ℝ) fun i => (((0 : ℝ) * v i : ℝ) : ℂ) := by
    have h3 := (hx.contDiff.differentiable (by simp) 0).hasFDerivAt.restrictScalars ℝ
    simpa [Pi.zero_def] using h3
  have h4 := h2.comp_hasDerivAt (0 : ℝ) h1
  refine (h4.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_
  · exact (hx.apply_real (t • v)).symm
  · show _ = I • (-I • fderiv ℂ (extendedOrbit W x) 0 fun i => (v i : ℂ))
    rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
    rfl

/-- The generator is linear in the direction. -/
theorem complexGenerator_eq_sum [DecidableEq ι]
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (b : ι → ℂ) :
    complexGenerator hW b = ∑ e, b e • complexGenerator hW (Pi.single e 1) := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [LinearMap.sum_apply, Submodule.coe_sum]
  show -I • fderiv ℂ (extendedOrbit W x) 0 b =
    ∑ e, b e • -I • fderiv ℂ (extendedOrbit W x) 0 (Pi.single e 1)
  conv_lhs => rw [pi_eq_sum_univ' b, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul, smul_comm]

/-- The Gaussian averages of an orbit are entire vectors. -/
theorem gaussian_mem_entireVectors
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (hM : ∀ u : ι → ℝ, ∑ e, ∑ f, u e * u f * M e f = 0) (hn : ∀ v x, ‖W v x‖ = ‖x‖)
    (hc : ∀ x, Continuous fun v => W v x) {r : ℝ} (hr : r ≠ 0) (x : H) :
    ∫ v : ι → ℝ, cexp (-1 * ∑ i, (v i : ℂ) ^ 2) • W (r⁻¹ • v) x ∈ entireVectors W := by
  set c : (ι → ℂ) → ι → ℂ := fun u f => 2 * r * u f - r⁻¹ * I * ∑ e, u e * M e f with hcdef
  have hcont : Continuous fun v : ι → ℝ => W (r⁻¹ • v) x := (hc x).comp (by fun_prop)
  have hgr : ExponentialGrowth fun v : ι → ℝ => W (r⁻¹ • v) x :=
    ⟨hcont.aestronglyMeasurable, ‖x‖, 0, le_rfl, fun v => by simp [hn]⟩
  refine ⟨fun u => cexp (-∑ i, (r * u i) ^ 2) •
    gaussianIntegral (fun v => W (r⁻¹ • v) x) (c u), ?_, fun u => ?_⟩
  · refine ContDiff.smul (by fun_prop) ((contDiff_gaussianIntegral hgr).comp ?_)
    simp only [hcdef]
    fun_prop
  · have hint := hgr.integrable 0
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hint
    rw [← ContinuousLinearMap.integral_comp_comm _ hint]
    rw [← integral_sub_right_eq_self (fun v : ι → ℝ =>
      W u (cexp (-1 * ∑ i, (v i : ℂ) ^ 2) • W (r⁻¹ • v) x)) (r • u), gaussianIntegral,
      ← integral_smul]
    refine integral_congr_ae (.of_forall fun v => ?_)
    have h1 := DFunLike.congr_fun (hW u (r⁻¹ • (v - r • u))) x
    have h2 : u + r⁻¹ • (v - r • u) = r⁻¹ • v := by
      rw [smul_sub, inv_smul_smul₀ hr, add_sub_cancel]
    have h3 : ∑ e, ∑ f, u e * (r⁻¹ • (v - r • u)) f * M e f =
        r⁻¹ * ∑ e, ∑ f, u e * v f * M e f := by
      have h4 : ∀ e f, u e * (r⁻¹ • (v - r • u)) f * M e f =
          r⁻¹ * (u e * v f * M e f) - u e * u f * M e f := fun e f => by
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        field_simp
      simp only [h4, Finset.sum_sub_distrib, ← Finset.mul_sum, hM, sub_zero]
    rw [h2, h3] at h1
    simp only [mul_apply_eq_comp, smul_apply] at h1
    simp only [map_smul, h1, smul_smul, ← Complex.exp_add]
    congr 2
    have h5 : ∑ i, c (fun i => (u i : ℂ)) i * (v i : ℂ) =
        2 * r * ∑ i, (u i : ℂ) * v i - r⁻¹ * I * ∑ e, ∑ f, (u e : ℂ) * v f * M e f := by
      simp only [hcdef, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h6 : ∑ i, (((v - r • u) i : ℝ) : ℂ) ^ 2 =
        ∑ i, (v i : ℂ) ^ 2 - 2 * r * ∑ i, (u i : ℂ) * v i + ∑ i, (r * (u i : ℂ)) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ofReal_sub, ofReal_mul]
      ring
    rw [h5, h6]
    push_cast
    ring

/-- The entire vectors are dense. -/
theorem dense_entireVectors
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (hM : ∀ u : ι → ℝ, ∑ e, ∑ f, u e * u f * M e f = 0) (h0 : W 0 = 1)
    (hn : ∀ v x, ‖W v x‖ = ‖x‖) (hc : ∀ x, Continuous fun v => W v x) :
    Dense (entireVectors W : Set H) := by
  intro x
  have hint := GaussianFourier.integrable_cexp_neg_mul_sum_add (ι := ι) (b := 1) (by norm_num) 0
  have hval := GaussianFourier.integral_cexp_neg_mul_sum_add (ι := ι) (b := 1) (by norm_num) 0
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hint hval
  set κ : ℂ := ∫ v : ι → ℝ, cexp (-1 * ∑ i, (v i : ℂ) ^ 2) with hκ
  have hκ0 : κ ≠ 0 := by
    rw [hval]
    simp [Real.pi_ne_zero]
  have hlim : Tendsto (fun n : ℕ => κ⁻¹ • ∫ v : ι → ℝ,
      cexp (-1 * ∑ i, (v i : ℂ) ^ 2) • W (((n : ℝ) + 1)⁻¹ • v) x) atTop (𝓝 x) := by
    have h1 : Tendsto (fun n : ℕ => ∫ v : ι → ℝ,
        cexp (-1 * ∑ i, (v i : ℂ) ^ 2) • W (((n : ℝ) + 1)⁻¹ • v) x) atTop
        (𝓝 (∫ v : ι → ℝ, cexp (-1 * ∑ i, (v i : ℂ) ^ 2) • x)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun v => ‖cexp (-1 * ∑ i, (v i : ℂ) ^ 2)‖ * ‖x‖) (fun n => ?_) (hint.norm.mul_const _)
        (fun n => .of_forall fun v => ?_) (.of_forall fun v => ?_)
      · exact hint.1.smul ((hc x).comp (by fun_prop)).aestronglyMeasurable
      · rw [norm_smul, hn]
      · refine Tendsto.const_smul ?_ _
        have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ • v) atTop (𝓝 0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v
          simpa using this
        have h3 := ((hc x).tendsto 0).comp h2
        simpa [h0, Function.comp_def] using h3
    rw [integral_smul_const, ← hκ] at h1
    simpa [smul_smul, hκ0] using h1.const_smul κ⁻¹
  refine mem_closure_of_tendsto hlim (.of_forall fun n => ?_)
  exact (entireVectors W).smul_mem _
    (gaussian_mem_entireVectors hW hM hn hc (Nat.cast_add_one_ne_zero n) x)

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {W : (ι → ℝ) → H →L[ℂ] H}

/-- The operators of opposite vectors are inverse to each other. -/
theorem mul_neg_eq_one
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (hM : ∀ u : ι → ℝ, ∑ e, ∑ f, u e * u f * M e f = 0) (h0 : W 0 = 1) (v : ι → ℝ) :
    W v * W (-v) = 1 := by
  have h : ∑ e, ∑ f, v e * (-v) f * M e f = 0 := by
    have : ∀ e f, v e * (-v) f * M e f = -(v e * v f * M e f) := fun e f => by
      simp only [Pi.neg_apply]
      ring
    simp only [this, Finset.sum_neg_distrib, hM, neg_zero]
  rw [hW, h, add_neg_cancel, h0]
  simp

/-- The adjoint of a Weyl operator is that of the opposite vector. -/
theorem inner_apply_left
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (hM : ∀ u : ι → ℝ, ∑ e, ∑ f, u e * u f * M e f = 0) (h0 : W 0 = 1)
    (hn : ∀ v x, ‖W v x‖ = ‖x‖) (v : ι → ℝ) (x y : H) :
    inner ℂ (W (-v) x) y = inner ℂ x (W v y) := by
  have h : W v (W (-v) x) = x := DFunLike.congr_fun (mul_neg_eq_one hW hM h0 v) x
  rw [← (LinearMap.norm_map_iff_inner_map_map (W v)).1 (hn v) (W (-v) x) y, h]

/-- The operators of purely imaginary vectors are symmetric. -/
theorem inner_complexOperator [CompleteSpace H]
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (hM : ∀ u : ι → ℝ, ∑ e, ∑ f, u e * u f * M e f = 0) (h0 : W 0 = 1)
    (hn : ∀ v x, ‖W v x‖ = ‖x‖) (k : ι → ℝ) (x y : entireVectors W) :
    inner ℂ (complexOperator hW (fun i => -I * k i) x : H) (y : H) =
      inner ℂ (x : H) (complexOperator hW (fun i => -I * k i) y : H) := by
  have hx := isEntireOrbit_extendedOrbit W x
  have hy := isEntireOrbit_extendedOrbit W y
  have hA : Differentiable ℂ fun z : ℂ => inner ℂ (x : H) (extendedOrbit W y fun i => z * k i) :=
    (innerSL ℂ (x : H)).differentiable.comp
      ((hy.contDiff.differentiable (by simp)).comp (by fun_prop))
  have hB : Differentiable ℂ fun z : ℂ => inner ℂ (y : H) (extendedOrbit W x fun i => -z * k i) :=
    (innerSL ℂ (y : H)).differentiable.comp
      ((hx.contDiff.differentiable (by simp)).comp (by fun_prop))
  have hB' : Differentiable ℂ fun z : ℂ => (starRingEnd ℂ)
      (inner ℂ (y : H) (extendedOrbit W x fun i => -(starRingEnd ℂ z) * k i)) := fun z => by
    have := (hB (starRingEnd ℂ z)).conj_conj
    simpa [Function.comp_def] using this
  have key := congrFun (eq_of_forall_ofReal hB' hA fun t => ?_) (-I)
  · simp only [inner_conj_symm, map_neg, conj_I, neg_neg] at key
    exact key
  · rw [inner_conj_symm, conj_ofReal]
    have h1 := hx.apply_real (-(t • k))
    have h2 := hy.apply_real (t • k)
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ofReal_neg, ofReal_mul] at h1 h2
    simp only [neg_mul]
    rw [h1, h2, inner_apply_left hW hM h0 hn]

end InnerProduct

end FurtherTheory.WeylOrbit
