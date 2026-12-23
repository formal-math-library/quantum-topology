/-
A function of the plane that vanishes on given rays.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Functions that vanish on rays

The product of the differences `z - ‖z‖ a p` vanishes on the rays through the points `a p` of the
unit circle only.  It is smooth off the origin and homogeneous, so the square of its absolute value
has no critical points off the rays.

## Main definitions

* `FurtherProofs.ContactClass.starProduct a`: the product.

## Main results

* `FurtherProofs.ContactClass.fderiv_starProduct_ne_zero`: it is not critical on the rays.
* `FurtherProofs.ContactClass.fderiv_sq_starProduct_ne_zero`: the square off the rays.
-/

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {ι : Type*} [Fintype ι] {a : ι → ℂ}

/-- A function of the plane that vanishes on the rays through the points `a p` only. -/
def starProduct (a : ι → ℂ) (z : ℂ) : ℂ := ∏ p, (z - ‖z‖ * a p)

theorem continuous_starProduct : Continuous (starProduct a) := by
  unfold starProduct
  fun_prop

theorem contDiffAt_starProduct {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (starProduct a) z := by
  unfold starProduct
  refine contDiffAt_prod fun p _ => contDiffAt_id.sub (ContDiffAt.mul ?_ contDiffAt_const)
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℝ hz)

theorem starProduct_eq_zero_iff {z : ℂ} : starProduct a z = 0 ↔ ∃ p, z = ‖z‖ * a p := by
  simp [starProduct, Finset.prod_eq_zero_iff, sub_eq_zero]

theorem starProduct_smul {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    starProduct a (t * z) = (t : ℂ) ^ Fintype.card ι * starProduct a z := by
  simp only [starProduct, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, Complex.ofReal_mul,
    mul_assoc, ← mul_sub]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- On a ray the function has no critical points. -/
theorem fderiv_starProduct_ne_zero (ha : Injective a) (ha1 : ∀ p, ‖a p‖ = 1) (p : ι) {r : ℝ}
    (hr : 0 < r) : fderiv ℝ (starProduct a) (r * a p) ≠ 0 := by
  classical
  intro h
  have ha0 : a p ≠ 0 := norm_pos_iff.1 ((ha1 p).symm ▸ one_pos)
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let c : ℝ → ℂ := fun t => r * (Complex.exp (t * Complex.I) * a p)
  let B : ℝ → ℂ := fun t => ∏ q ∈ Finset.univ.erase p, (c t - r * a q)
  have hc : HasDerivAt c (r * (Complex.I * a p)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
    simpa using (h1.cexp.mul_const (a p)).const_mul (r : ℂ)
  have hc0 : c 0 = r * a p := by simp [c]
  have hcn : ∀ t, ‖c t‖ = r := fun t => by
    simp [c, ha1, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]
  have hY : (fun t => c t - r * a p) * B = starProduct a ∘ c := funext fun t => by
    simp only [comp_apply, Pi.mul_apply, starProduct, hcn, B]
    exact Finset.mul_prod_erase _ (fun q => c t - r * a q) (Finset.mem_univ p)
  have hB : DifferentiableAt ℝ B 0 :=
    DifferentiableAt.fun_finsetProd fun q _ => hc.differentiableAt.sub_const _
  have h1 := (hc.sub_const (r * a p)).mul hB.hasDerivAt
  have h2 : HasFDerivAt (starProduct a) (0 : ℂ →L[ℝ] ℂ) (c 0) := by
    have h3 := (contDiffAt_starProduct (a := a) (hc0 ▸ mul_ne_zero hr0 ha0 :
      c 0 ≠ 0)).differentiableAt (by simp)
    exact h3.hasFDerivAt.congr_fderiv (by rw [hc0, h])
  have h3 := (h2.comp_hasDerivAt (0 : ℝ) hc).unique (hY ▸ h1)
  rw [hc0, sub_self, zero_mul, add_zero] at h3
  refine mul_ne_zero (mul_ne_zero hr0 (mul_ne_zero Complex.I_ne_zero ha0)) ?_ h3.symm
  refine Finset.prod_ne_zero_iff.2 fun q hq => ?_
  rw [hc0, ← mul_sub]
  exact mul_ne_zero hr0 (sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hq) (ha h).symm)

/-- Off the rays the square of the absolute value has no critical points. -/
theorem fderiv_sq_starProduct_ne_zero [Nonempty ι] {z : ℂ} (hz : z ≠ 0)
    (h : starProduct a z ≠ 0) :
    fderiv ℝ (fun z => (starProduct a z).re ^ 2 + (starProduct a z).im ^ 2) z ≠ 0 := by
  intro h0
  let F : ℂ → ℝ := fun z => (starProduct a z).re ^ 2 + (starProduct a z).im ^ 2
  have hs := (contDiffAt_starProduct (a := a) hz).differentiableAt (by simp)
  have hF : DifferentiableAt ℝ F z :=
    ((Complex.reCLM.differentiableAt.comp z hs).pow 2).add
      ((Complex.imCLM.differentiableAt.comp z hs).pow 2)
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z 1 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).mul_const z
  have h1 : HasFDerivAt F (0 : ℂ →L[ℝ] ℝ) ((1 : ℝ) * z) := by
    rw [Complex.ofReal_one, one_mul]
    exact hF.hasFDerivAt.congr_fderiv h0
  have h2 : (fun t : ℝ => t ^ (2 * Fintype.card ι) * F z) =ᶠ[𝓝 1] F ∘ fun t : ℝ => (t : ℂ) * z := by
    filter_upwards [lt_mem_nhds one_pos] with t ht
    have h3 : ∀ w : ℂ, w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := fun w => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    simp only [F, comp_apply, h3, starProduct_smul ht.le, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ht.le]
    ring
  have h3 := ((h1.comp_hasDerivAt (1 : ℝ) hc).congr_of_eventuallyEq h2).unique
    ((hasDerivAt_pow (2 * Fintype.card ι) (1 : ℝ)).mul_const (F z))
  have h4 : F z ≠ 0 := by
    have h5 : F z = ‖starProduct a z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [F]
      ring
    rw [h5]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 h)
  simp [h4] at h3

end FurtherProofs.ContactClass
