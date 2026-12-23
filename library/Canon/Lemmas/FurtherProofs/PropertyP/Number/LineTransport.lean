/-
Linear equations along the horizontal lines of the plane.
-/
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Equation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Transport along horizontal lines

A linear equation for the derivative along the horizontal lines of the plane has a unique solution
with given values on a vertical line, and it is smooth.  A smooth function without zeros on the line
has a smooth logarithm.

## Main results

* `FurtherProofs.PropertyP.eq_zero_of_fderiv_one_eq`: uniqueness.
* `FurtherProofs.PropertyP.exists_fderiv_one_eq`: existence.
* `FurtherProofs.PropertyP.exists_exp_eq_of_periodic`: the logarithm of a periodic function.
-/

open Set Topology MeasureTheory
open scoped ContDiff Real
open Complex (I)

noncomputable section

namespace FurtherProofs.PropertyP

/-- A solution of a linear equation along a horizontal line that vanishes at one point vanishes. -/
theorem eq_zero_of_fderiv_one_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℂ → E →L[ℝ] E} (hA : Continuous A) {σ : ℂ → E} (hσ : Differentiable ℝ σ) {z z₀ : ℂ}
    (hz : z.im = z₀.im) (h0 : σ z₀ = 0)
    (h : ∀ u : ℂ, u.im = z₀.im → u.re ∈ uIcc z₀.re z.re → fderiv ℝ σ u 1 = A u (σ u)) :
    σ z = 0 := by
  set r : ℝ := z.re - z₀.re with hr
  have hzr : z = z₀ + r := Complex.ext (by simp [r]) (by simp [hz])
  have hu : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z₀ + (t * r : ℝ)) (r : ℂ) t := fun t => by
    simpa using ((hasDerivAt_id t).mul_const r).ofReal_comp.const_add z₀
  have hc : Continuous fun t : ℝ => r • A (z₀ + (t * r : ℝ)) :=
    (hA.comp (by fun_prop)).const_smul r
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hc.continuousOn
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => σ (z₀ + (t * r : ℝ)))
      ((r • A (z₀ + (t * r : ℝ))) (σ (z₀ + (t * r : ℝ)))) t := fun t ht => by
    refine ((hσ _).hasFDerivAt.comp_hasDerivAt t (hu t)).congr_deriv ?_
    have h1 : (r : ℂ) = r • (1 : ℂ) := by simp
    rw [h1, map_smul, h _ (by simp) ?_]
    · rfl
    · have h2 : (z₀ + (t * r : ℝ)).re = z₀.re + t * (z.re - z₀.re) := by simp [r]
      rw [h2]
      rcases le_total z₀.re z.re with h3 | h3
      · rw [uIcc_of_le h3]
        constructor <;> nlinarith [ht.1, ht.2]
      · rw [uIcc_of_ge h3]
        constructor <;> nlinarith [ht.1, ht.2]
  have h1 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simpa using h0)
    (fun t ht => ((r • A (z₀ + (t * r : ℝ))).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hK t (Ico_subset_Icc_self ht)) (norm_nonneg _))) 1
      ⟨zero_le_one, le_rfl⟩
  rw [hzr]
  simpa using h1

/-- Two solutions of a linear equation along a horizontal line that agree at one point agree. -/
theorem eq_of_fderiv_one_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℂ → E →L[ℝ] E} (hA : Continuous A) {σ τ : ℂ → E} (hσ : Differentiable ℝ σ)
    (hτ : Differentiable ℝ τ) {z z₀ : ℂ} (hz : z.im = z₀.im) (h0 : σ z₀ = τ z₀)
    (h : ∀ u : ℂ, u.im = z₀.im → u.re ∈ uIcc z₀.re z.re → fderiv ℝ σ u 1 = A u (σ u))
    (h' : ∀ u : ℂ, u.im = z₀.im → u.re ∈ uIcc z₀.re z.re → fderiv ℝ τ u 1 = A u (τ u)) :
    σ z = τ z := by
  refine sub_eq_zero.1 (eq_zero_of_fderiv_one_eq hA (hσ.sub hτ) hz (sub_eq_zero.2 h0)
    fun u hu hu' => ?_)
  rw [((hσ u).hasFDerivAt.sub (hτ u).hasFDerivAt).fderiv, Pi.sub_apply, map_sub, ← h u hu hu',
    ← h' u hu hu']
  rfl

/-- A linear equation along the horizontal lines has a smooth solution with given values on a
vertical line. -/
theorem exists_fderiv_one_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Nontrivial E] {A : ℂ → E →L[ℝ] E} (hA : ContDiff ℝ ∞ A) {p : ℂ → E} (hp : ContDiff ℝ ∞ p)
    (t : ℝ) : ∃ σ : ℂ → E, ContDiff ℝ ∞ σ ∧ (∀ z, z.re = t → σ z = p z) ∧
      ∀ z, fderiv ℝ σ z 1 = A z (σ z) := by
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * I :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  obtain ⟨G, hG, hG0, hGd⟩ := FurtherTheory.Faithful.exists_contDiff_fundamental
    (β := fun q : ℝ × ℝ => A ((t + q.2 : ℝ) + q.1 * I))
    (hA.comp (hc.comp ((contDiff_const.add contDiff_snd).prodMk contDiff_fst)))
  have h1 : ContDiff ℝ ∞ fun z : ℂ => G (z.im, z.re - t) (p (t + z.im * I)) :=
    (hG.comp (Complex.imCLM.contDiff.prodMk (Complex.reCLM.contDiff.sub contDiff_const))).clm_apply
      (hp.comp (hc.comp (contDiff_const.prodMk Complex.imCLM.contDiff)))
  refine ⟨_, h1, fun z hz => ?_, fun z => ?_⟩
  · rw [hz, sub_self, hG0, ← hz, Complex.re_add_im]
    rfl
  · have h2 : HasDerivAt (fun r : ℝ => z - z.re + r) 1 z.re := by
      simpa using (hasDerivAt_id z.re).ofReal_comp.const_add (z - z.re)
    have h3 := (h1.differentiable (by simp) (z - z.re + z.re)).hasFDerivAt.comp_hasDerivAt z.re h2
    have h4 := ((hGd z.im (z.re - t)).comp_sub_const z.re t).clm_apply
      (hasDerivAt_const z.re (p (t + z.im * I)))
    have h5 : (fun r : ℝ => G (z.im, r - t) (p (t + z.im * I))) =
        (fun z : ℂ => G (z.im, z.re - t) (p (t + z.im * I))) ∘ fun r : ℝ => z - z.re + r := by
      funext r
      simp
    rw [h5] at h4
    have h6 := h3.unique h4
    simpa using h6

/-- A smooth function without zeros and with a period has a logarithm which grows by a multiple of
`2 π i` over the period. -/
theorem exists_exp_eq_of_periodic {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (h0 : ∀ t, f t ≠ 0) {T : ℝ}
    (hp : ∀ t, f (t + T) = f t) : ∃ (k : ℤ) (g : ℝ → ℂ), ContDiff ℝ ∞ g ∧
      (∀ t, Complex.exp (g t) = f t) ∧ ∀ t, g (t + T) = g t + k * (2 * π * I) := by
  have hd : ContDiff ℝ ∞ fun t => deriv f t / f t := by
    have h1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
    simp only [div_eq_mul_inv]
    exact h1.mul (hf.inv h0)
  set g : ℝ → ℂ := fun t => Complex.log (f 0) + ∫ u in (0 : ℝ)..t, deriv f u / f u
  have hg : ∀ t, HasDerivAt g (deriv f t / f t) t := fun t =>
    ((hd.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _
  have hgs : ContDiff ℝ ∞ g := by
    refine contDiff_infty_iff_deriv.2 ⟨fun t => (hg t).differentiableAt, ?_⟩
    rw [show deriv g = fun t => deriv f t / f t from funext fun t => (hg t).deriv]
    exact hd
  have he : ∀ t, Complex.exp (g t) = f t := fun t => by
    have h1 : ∀ t, HasDerivAt (fun t => f t * Complex.exp (-g t)) 0 t := fun t => by
      refine (((hf.differentiable (by simp) t).hasDerivAt).mul (hg t).neg.cexp).congr_deriv ?_
      field_simp [h0 t]
      ring
    have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv)
      t 0
    have h3 : f 0 * Complex.exp (-g 0) = 1 := by
      simp [g, Complex.exp_neg, Complex.exp_log (h0 0), mul_inv_cancel₀ (h0 0)]
    rw [h3, Complex.exp_neg, mul_inv_eq_one₀ (Complex.exp_ne_zero _)] at h2
    exact h2.symm
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (show Complex.exp (g (0 + T)) =
    Complex.exp (g 0) by rw [he, he, hp])
  refine ⟨k, g, hgs, he, fun t => ?_⟩
  have h1 : ∀ t, HasDerivAt (fun t => g (t + T) - g t) 0 t := fun t => by
    refine (((hg (t + T)).comp_add_const t T).sub (hg t)).congr_deriv ?_
    have h2 : deriv f (t + T) = deriv f t := by
      rw [← deriv_comp_add_const]
      simp only [hp]
    rw [h2, hp, sub_self]
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv)
    t 0
  rw [hk, add_sub_cancel_left] at h2
  exact sub_eq_iff_eq_add'.1 h2

end FurtherProofs.PropertyP
