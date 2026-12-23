import Canon.Lemmas.FurtherTheorems.AndersenKashaev.ChiFigureEight
import Canon.Lemmas.StateIntegral.BalancedIntegral

/-!
# The symmetry of the integrals `χ(x)` of the figure-eight knot

By the Fourier transform of the quantum dilogarithm the function `χ(x)` of Andersen and Kashaev for
the figure-eight knot is an exponential times an even function of `x`.  This file does not use the
definition of the function.

## Main results

* `FurtherTheorems.AndersenKashaev.integral_figureEightKernel_eq_mul`: the even form of the integral.
* `FurtherTheorems.AndersenKashaev.integral_figureEightKernel_neg`: the symmetry.
-/

noncomputable section

open Complex MeasureTheory Filter QuantisationTheory.FiveTwo StateIntegral
open scoped Real ComplexConjugate

namespace FurtherTheorems.AndersenKashaev

/-- The even integrand. -/
def evenKernel (b : ℝ) (x : ℝ) (y : ℂ) : ℂ :=
  exp (π * I * (x ^ 2 + y ^ 2)) / (faddeevPhi b (y - x) * faddeevPhi b (y + x))

variable {b ε η : ℝ}

/-- The integrand is even in `x`. -/
theorem evenKernel_neg (b x : ℝ) (y : ℂ) : evenKernel b (-x) y = evenKernel b x y := by
  rw [evenKernel, evenKernel, ofReal_neg, neg_sq, sub_neg_eq_add, ← sub_eq_add_neg,
    mul_comm (faddeevPhi b _)]

/-- **The even form**: the integral is an exponential times an even function of `x`. -/
theorem integral_figureEightKernel_eq_mul (hb : 0 < b) (hb1 : b ≤ 1) (x : ℝ) (h0 : 0 < η)
    (h1 : η < phiHalfWidth b) :
    ∫ t : ℝ, figureEightKernel b x (t - η * I) =
      exp (π * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12) * exp (2 * π * phiHalfWidth b * x) *
        ∫ t : ℝ, evenKernel b x (t - η * I) := by
  have hp := isParameter_ofReal hb
  set h := phiHalfWidth b with hh
  have hw : halfWidth (b : ℂ) = h := by
    simp [halfWidth, AndersenKashaev.width, hh, phiHalfWidth, ← ofReal_inv]
  -- the height of the first line and the tilt
  obtain ⟨ε, he0, he1⟩ := exists_between (show h - η < h by linarith)
  have he : 0 < ε := by linarith
  set τ : ℝ := η - h with hτ
  rw [integral_figureEightKernel_eq hp x h0 (by rwa [hw]) he (by rwa [hw])]
  set a : ℂ := (ε : ℝ) * I with ha
  have hai : a.im = ε := by simp [ha]
  have haa : |a.im| < h := by rwa [hai, abs_of_pos he]
  have hae : |(-a).im| < h := by rwa [neg_im, abs_neg]
  set g : ℝ → ℂ := fun t => exp (2 * π * τ * (x - t) + 2 * π * I * x * (2 * (t - a) - x)) /
    faddeevPhi b (t + -a) with hg
  set T : ℝ → ℂ := tiltedPhiHat b a τ with hT
  have hτ0 : τ < 0 := by linarith
  have hτ1 : -ε < τ := by linarith
  have hTi : Integrable T := integrable_tiltedPhiHat hb haa hτ0 (by rwa [hai])
  -- the integral over `t` for a fixed `s`
  have hM : ∀ s : ℝ, (-(s + τ * I + 2 * x) : ℂ).im = -τ := fun s => by simp
  have hgs : ∀ s t : ℝ, exp (-(2 * π * I * s * (x - t : ℝ))) * g t =
      exp (2 * π * τ * x - 2 * π * I * s * x - 2 * π * I * x * (2 * a + x)) *
        (exp (-(2 * π * I * -(s + τ * I + 2 * x) * t)) / faddeevPhi b (t + -a)) := fun s t => by
    rw [hg]
    simp only
    rw [mul_div_assoc', mul_div_assoc', ← exp_add, ← exp_add]
    congr 2
    push_cast
    linear_combination (-(2 * π * τ * t) : ℂ) * I_sq
  have hgi : Integrable g := by
    have h2 := (integrable_exp_div_faddeevPhi hb (e := -a) (M := -((0 : ℝ) + τ * I + 2 * x)) hae
      (by rw [hM]; linarith) (by rw [hM, neg_im, neg_neg, hai]; linarith)).const_mul
      (exp (2 * π * τ * x - 2 * π * I * (0 : ℝ) * x - 2 * π * I * x * (2 * a + x)))
    refine h2.congr (.of_forall fun t => ?_)
    simp only [← hgs]
    simp
  have hprod : Integrable (fun p : ℝ × ℝ => T p.2 * exp (-(2 * π * I * p.2 * (x - p.1 : ℝ))) *
      g p.1) (volume.prod volume) := by
    refine ((hgi.mul_prod hTi).mul_bdd (c := 1)
      (g := fun p : ℝ × ℝ => exp (-(2 * π * I * p.2 * (x - p.1 : ℝ))))
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun p => ?_)).congr
      (.of_forall fun p => ?_)
    · rw [norm_exp]
      simp
    · simp only
      ring
  have hinner : ∀ s : ℝ, ∫ t : ℝ, T s * exp (-(2 * π * I * s * (x - t : ℝ))) * g t =
      exp (2 * π * (h + η) * x) * (exp (-(2 * π * I * x * (s + x))) *
        (faddeevPhi b (s + η * I + 2 * x) / faddeevPhi b (-(s + η * I)))) := fun s => by
    have h3 : -(τ * I) - h * I = -(η * I) := by rw [hτ]; push_cast; ring
    simp only [mul_assoc (T s)]
    rw [integral_const_mul]
    simp only [hgs]
    rw [integral_const_mul, integral_exp_div_faddeevPhi hb hb1 hae (by rw [hM]; linarith)
      (by rw [hM, neg_im, neg_neg, hai]; linarith), hT, tiltedPhiHat, ← hh,
      show -((s : ℂ) + τ * I) - h * I = -(s + η * I) by linear_combination h3,
      show -(-((s : ℂ) + τ * I + 2 * x)) + h * I = s + η * I + 2 * x by linear_combination -h3]
    have h4 : betaKappa b * conj (betaKappa b) = 1 := by
      rw [mul_conj, normSq_eq_norm_sq, norm_betaKappa hb hb1]
      norm_num
    have h5 : exp (-2 * π * I * (s + τ * I) * (a - h * I)) *
        exp (2 * π * τ * x - 2 * π * I * s * x - 2 * π * I * x * (2 * a + x)) *
        exp (2 * π * I * -(s + τ * I + 2 * x) * (-a + h * I)) =
        exp (2 * π * (h + η) * x) * exp (-(2 * π * I * x * (s + x))) := by
      rw [← exp_add, ← exp_add, ← exp_add, hτ]
      congr 1
      push_cast
      linear_combination (-(4 * π * h * x) : ℂ) * I_sq
    linear_combination (faddeevPhi b (s + η * I + 2 * x) / faddeevPhi b (-(s + η * I))) *
      (h5 + exp (-2 * π * I * (s + τ * I) * (a - h * I)) *
        exp (2 * π * τ * x - 2 * π * I * s * x - 2 * π * I * x * (2 * a + x)) *
        exp (2 * π * I * -(s + τ * I + 2 * x) * (-a + h * I)) * h4)
  calc ∫ t : ℝ, figureEightKernel b x (t - ε * I)
      = ∫ t : ℝ, ∫ s : ℝ, T s * exp (-(2 * π * I * s * (x - t : ℝ))) * g t := by
        refine integral_congr_ae (.of_forall fun t => ?_)
        simp only
        rw [integral_mul_const, hT, integral_tiltedPhiHat_mul_exp hb hb1 haa hτ0 (by rwa [hai]),
          tiltedPhi, figureEightKernel, hg]
        simp only [AndersenKashaev.faddeevPhiC_ofReal hb]
        have h6 : exp (2 * π * I * (τ * I) * (x - t : ℝ)) *
            exp (2 * π * τ * (x - t) + 2 * π * I * x * (2 * (t - a) - x)) =
            exp (2 * π * I * x * (2 * (t - a) - x)) := by
          rw [← exp_add]
          congr 1
          push_cast
          linear_combination (2 * π * τ * (x - t) : ℂ) * I_sq
        rw [← ha, ← h6, ← sub_eq_add_neg, show ((x - t : ℝ) : ℂ) + a = x - (t - a) by
          push_cast; ring]
        ring
    _ = ∫ s : ℝ, ∫ t : ℝ, T s * exp (-(2 * π * I * s * (x - t : ℝ))) * g t :=
        integral_integral_swap hprod
    _ = _ := by
        simp only [hinner]
        rw [integral_const_mul, ← integral_sub_left_eq_self _ volume (-x), ← integral_const_mul,
          ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun t => ?_)
        simp only
        set y : ℂ := (t : ℂ) - η * I with hy
        have him : |(y - x).im| < h := by simp [hy, abs_of_pos h0, h1]
        have h6 := faddeevPhi_mul_neg hb him
        have h7 : faddeevPhi b (y - x) ≠ 0 := faddeevPhi_ne_zero' hb him
        rw [show ((-x - t : ℝ) : ℂ) + η * I + 2 * x = -(y - x) by rw [hy]; push_cast; ring,
          show -(((-x - t : ℝ) : ℂ) + η * I) = y + x by rw [hy]; push_cast; ring,
          eq_div_of_mul_eq h7 ((mul_comm _ _).trans h6), evenKernel]
        have h8 : exp (2 * π * (h + η) * x) * exp (-(2 * π * I * x * ((-x - t : ℝ) + x))) *
            exp (π * I * (y - x) ^ 2) = exp (2 * π * h * x) * exp (π * I * (x ^ 2 + y ^ 2)) := by
          rw [← exp_add, ← exp_add, ← exp_add]
          congr 1
          rw [hy]
          push_cast
          linear_combination (2 * π * η * x : ℂ) * I_sq
        linear_combination exp (π * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12) /
          (faddeevPhi b (y - x) * faddeevPhi b (y + x)) * h8

/-- **The symmetry**: a change of the sign of `x` multiplies the integral by an exponential. -/
theorem integral_figureEightKernel_neg (hb : 0 < b) (x : ℝ) (h0 : 0 < η)
    (h1 : η < phiHalfWidth b) :
    ∫ t : ℝ, figureEightKernel b (-x) (t - η * I) =
      exp (-(4 * π * phiHalfWidth b * x)) * ∫ t : ℝ, figureEightKernel b x (t - η * I) := by
  wlog hb1 : b ≤ 1 generalizing b
  · have hp := isParameter_ofReal hb
    have hi : phiHalfWidth b⁻¹ = phiHalfWidth b := by
      rw [phiHalfWidth, phiHalfWidth, inv_inv, add_comm]
    have h : ∀ z, faddeevPhiC ((b⁻¹ : ℝ) : ℂ) z = faddeevPhiC b z := fun z => by
      rw [ofReal_inv]
      exact AndersenKashaev.faddeevPhiC_inv_apply hp.re_pos hp.im_eq_zero_or_normSq_eq_one z
    have h2 := this (inv_pos.2 hb) (by rwa [hi]) (inv_le_one_of_one_le₀ (not_le.1 hb1).le)
    simpa only [figureEightKernel, h, hi] using h2
  rw [integral_figureEightKernel_eq_mul hb hb1 _ h0 h1,
    integral_figureEightKernel_eq_mul hb hb1 _ h0 h1]
  have h2 : exp (2 * π * phiHalfWidth b * (-x : ℝ)) =
      exp (-(4 * π * phiHalfWidth b * x)) * exp (2 * π * phiHalfWidth b * x) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring
  simp only [evenKernel_neg, h2]
  ring

end FurtherTheorems.AndersenKashaev

end
