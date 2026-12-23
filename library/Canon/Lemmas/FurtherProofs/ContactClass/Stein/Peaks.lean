/-
Peak functions of a real function with a potential on the complex plane of dimension two.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Peak functions

Let `r = 2 Re h + u` with `h` holomorphic and `u` strictly convex.  For every point `a` there is a
holomorphic function whose square has the size of `exp (k r)` at `a` and is smaller by a Gaussian
factor elsewhere.

## Main definitions

* `FurtherProofs.ContactClass.Stein.holoDeriv u a`: the complex linear part of the derivative.
* `FurtherProofs.ContactClass.Stein.remainder u a b`: the remainder of first order of `u` at `a`.
* `FurtherProofs.ContactClass.Stein.peak k u h a`: the peak function.
-/

open scoped ContDiff
open Set Metric

noncomputable section

namespace FurtherProofs.ContactClass.Stein

/-- The complex linear part of the derivative of a real function. -/
def holoDeriv (u : ℂ × ℂ → ℝ) (a : ℂ × ℂ) : ℂ × ℂ →L[ℂ] ℂ :=
  (2 : ℂ)⁻¹ • StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ u a)

/-- The remainder of first order of `u` at `a`. -/
def remainder (u : ℂ × ℂ → ℝ) (a b : ℂ × ℂ) : ℝ := u b - u a - fderiv ℝ u a (b - a)

/-- The peak function at `a` with the parameter `k`. -/
def peak (k : ℝ) (u : ℂ × ℂ → ℝ) (h : ℂ × ℂ → ℂ) (a b : ℂ × ℂ) : ℂ :=
  Complex.exp (k * (h b + (u a / 2 : ℝ) + holoDeriv u a (b - a)))

variable {u : ℂ × ℂ → ℝ} {h : ℂ × ℂ → ℂ} {a b : ℂ × ℂ}

/-- The real part of the complex linear part is half the derivative. -/
theorem re_holoDeriv (v : ℂ × ℂ) : (holoDeriv u a v).re = fderiv ℝ u a v / 2 := by
  have h1 : (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ u a) v).re = fderiv ℝ u a v :=
    StrongDual.re_extendRCLike_apply (𝕜 := ℂ) _ v
  rw [holoDeriv, smul_apply, smul_eq_mul, ← h1, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul]
  ring

/-- The complex linear part as a combination of two values of the derivative. -/
theorem holoDeriv_apply (v : ℂ × ℂ) : holoDeriv u a v =
    ((fderiv ℝ u a v : ℝ) - Complex.I * (fderiv ℝ u a (Complex.I • v) : ℝ)) / 2 := by
  rw [holoDeriv, smul_apply, StrongDual.extendRCLike_apply, smul_eq_mul, inv_mul_eq_div]
  rfl

/-- **The size of the peak function.** -/
theorem norm_peak (k : ℝ) : ‖peak k u h a b‖ =
    Real.exp (k / 2 * ((2 * (h b).re + u b) - remainder u a b)) := by
  rw [peak, Complex.norm_exp, Complex.re_ofReal_mul, Complex.add_re, Complex.add_re,
    Complex.ofReal_re, re_holoDeriv, remainder]
  congr 1
  ring

/-- The peak function is holomorphic. -/
theorem differentiable_peak (hh : Differentiable ℂ h) (k : ℝ) :
    Differentiable ℂ (peak k u h a) := by
  unfold peak
  fun_prop

/-- The complex linear part of the derivative of a sum with twice a real part. -/
theorem holoDeriv_add_re (hu : DifferentiableAt ℝ u b) (hh : DifferentiableAt ℂ h b) :
    holoDeriv (fun z => u z + 2 * (h z).re) b = holoDeriv u b + fderiv ℂ h b := by
  have h1 : HasFDerivAt (fun z => u z + 2 * (h z).re)
      (fderiv ℝ u b + (2 : ℝ) • Complex.reCLM.comp ((fderiv ℂ h b).restrictScalars ℝ)) b :=
    hu.hasFDerivAt.add ((Complex.reCLM.hasFDerivAt.comp b
      (hh.hasFDerivAt.restrictScalars ℝ)).const_mul 2)
  refine ContinuousLinearMap.ext fun v => ?_
  have h2 : fderiv ℂ h b (Complex.I • v) = Complex.I * fderiv ℂ h b v := by
    rw [map_smul, smul_eq_mul]
  simp only [holoDeriv_apply, h1.fderiv, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', h2, Complex.reCLM_apply, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

/-- A function whose second derivative is at least `K` on the unit interval. -/
theorem le_of_le_second_deriv {φ φ' φ'' : ℝ → ℝ} (h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t) {K : ℝ}
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, K ≤ φ'' t) : K / 2 ≤ φ 1 - φ 0 - φ' 0 := by
  have key : ∀ {f f' : ℝ → ℝ}, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t) →
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f' t) → ∀ t ∈ Icc (0 : ℝ) 1, f 0 ≤ f t := fun {f f'} hf hf' t ht =>
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hf s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => hf' s (interior_subset hs)) ⟨le_rfl, zero_le_one⟩ ht ht.1
  have h3 := key (f := fun t => φ' t - K * t) (f' := fun t => φ'' t - K)
    (fun t ht => (h2 t ht).sub (by simpa using (hasDerivAt_id t).const_mul K))
    fun t ht => sub_nonneg.2 (hK t ht)
  have h4 := key (f := fun t => φ t - φ' 0 * t - K / 2 * t ^ 2)
    (f' := fun t => φ' t - φ' 0 - K * t)
    (fun t ht => by
      refine (((h1 t ht).sub (by simpa using (hasDerivAt_id t).const_mul (φ' 0))).sub
        ((hasDerivAt_pow 2 t).const_mul (K / 2))).congr_deriv ?_
      simp
      ring)
    (fun t ht => by have := h3 t ht; simp at this; linarith) 1 ⟨zero_le_one, le_rfl⟩
  simp at h4
  linarith

/-- Taylor's formula of second order with bounds for the second derivative. -/
theorem remainder_mem_Icc {S : Set (ℂ × ℂ)} (hS : Convex ℝ S) (hu : ∀ z ∈ S, ContDiffAt ℝ 2 u z)
    {l B : ℝ} (hl : ∀ z ∈ S, ∀ v : ℂ × ℂ, l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ u) z v v)
    (hB : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ B) (ha : a ∈ S) (hb : b ∈ S) :
    remainder u a b ∈ Icc (l / 2 * ‖b - a‖ ^ 2) (B / 2 * ‖b - a‖ ^ 2) := by
  set v := b - a with hv
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, a + t • v ∈ S := fun t ht =>
    hS.add_smul_sub_mem ha hb ht
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => a + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add a
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => u (a + t • v))
      (fderiv ℝ u (a + t • v) v) t := fun t ht =>
    ((hu _ (hz t ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline t)
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => fderiv ℝ u (a + t • v) v)
      (fderiv ℝ (fderiv ℝ u) (a + t • v) v v) t := fun t ht => by
    have h := (((hu _ (hz t ht)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline t)
    simpa using h.clm_apply (hasDerivAt_const t v)
  have h3 := le_of_le_second_deriv h1 h2 fun t ht => hl _ (hz t ht) v
  have hup : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ (fderiv ℝ u) (a + t • v) v v ≤ B * ‖v‖ ^ 2 :=
    fun t ht => by
      refine (Real.le_norm_self _).trans ((ContinuousLinearMap.le_opNorm₂ _ v v).trans ?_)
      rw [mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (hB _ (hz t ht)) (sq_nonneg _)
  have h4 := le_of_le_second_deriv (fun t ht => (h1 t ht).neg) (fun t ht => (h2 t ht).neg)
    fun t ht => neg_le_neg (hup t ht)
  have e : a + v = b := by rw [hv]; abel
  simp only [Pi.neg_apply, one_smul, zero_smul, add_zero, e] at h3 h4
  rw [remainder, ← hv]
  constructor <;> linarith

/-- The peak function of `u`, `h` at `a` multiplied by the affine function with coefficients `q`. -/
def peakTerm (R : ℝ) (u : ℂ × ℂ → ℝ) (h : ℂ × ℂ → ℂ) (a : ℂ × ℂ) (q : Fin 3 → ℂ) (b : ℂ × ℂ) : ℂ :=
  peak (R ^ 2) u h a b * (q 0 + R * (q 1 * (b.1 - a.1) + q 2 * (b.2 - a.2)))

/-- A term is holomorphic. -/
theorem differentiable_peakTerm (hh : Differentiable ℂ h) (R : ℝ) (q : Fin 3 → ℂ) :
    Differentiable ℂ (peakTerm R u h a q) :=
  (differentiable_peak hh _).mul (by fun_prop)

/-- **The size of a term.** -/
theorem norm_peakTerm_le {R l : ℝ} (hR : 0 ≤ R) (q : Fin 3 → ℂ)
    (hl : l / 2 * ‖b - a‖ ^ 2 ≤ remainder u a b) : ‖peakTerm R u h a q b‖ ≤
      ‖q‖ * ((1 + 2 * (R * ‖b - a‖)) * Real.exp (-(l / 4 * (R * ‖b - a‖) ^ 2))) *
        Real.exp (R ^ 2 / 2 * (2 * (h b).re + u b)) := by
  have h1 : ‖q 0 + R * (q 1 * (b.1 - a.1) + q 2 * (b.2 - a.2))‖ ≤
      ‖q‖ * (1 + 2 * (R * ‖b - a‖)) := by
    have e1 : ‖b.1 - a.1‖ ≤ ‖b - a‖ := norm_fst_le (b - a)
    have e2 : ‖b.2 - a.2‖ ≤ ‖b - a‖ := norm_snd_le (b - a)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR]
    have e3 : ‖q 1 * (b.1 - a.1) + q 2 * (b.2 - a.2)‖ ≤ ‖q‖ * ‖b - a‖ + ‖q‖ * ‖b - a‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      gcongr <;> exact norm_le_pi_norm q _
    calc _ ≤ ‖q‖ + R * (‖q‖ * ‖b - a‖ + ‖q‖ * ‖b - a‖) := by
          gcongr
          exact norm_le_pi_norm q 0
      _ = _ := by ring
  rw [peakTerm, norm_mul, norm_peak, mul_comm]
  have h2 : Real.exp (R ^ 2 / 2 * ((2 * (h b).re + u b) - remainder u a b)) ≤
      Real.exp (-(l / 4 * (R * ‖b - a‖) ^ 2)) *
        Real.exp (R ^ 2 / 2 * (2 * (h b).re + u b)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left hl (show 0 ≤ R ^ 2 / 2 by positivity)
    linarith
  calc _ ≤ ‖q‖ * (1 + 2 * (R * ‖b - a‖)) * (Real.exp (-(l / 4 * (R * ‖b - a‖) ^ 2)) *
        Real.exp (R ^ 2 / 2 * (2 * (h b).re + u b))) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

end FurtherProofs.ContactClass.Stein
