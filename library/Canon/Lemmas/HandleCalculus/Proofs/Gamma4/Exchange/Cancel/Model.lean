/-
The functions of the model in which a saddle cancels against the cap of its loop.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Model
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The sections of the model of a cancellation

In the model the sections are `w.im ^ 2 + axisProfile w.re + s * saddleBump w`: near the saddle
the standard one, and turned positive along the axis left of `-5/2`, so that the zeros on the
left bound a disc. The derivative across the axis vanishes only on the axis.

## Main results

* `HandleCalculus.Gamma4.fderiv_modelSection_I`, `HandleCalculus.Gamma4.fderiv_modelSection_one`
* `HandleCalculus.Gamma4.exists_branch`: the two branches of the top section as graphs.
-/

noncomputable section

open Set Filter Function Metric
open scoped ContDiff Topology

namespace HandleCalculus.Gamma4

/-- The bump as a function of the squared norm. -/
def bumpProfile (S : ℝ) : ℝ :=
  Real.smoothTransition (4 / 3 * (1 - S))

/-- Minus the square, turned positive left of `-5/2`. -/
def axisProfile (x : ℝ) : ℝ :=
  -x ^ 2 * (1 - 2 * Real.smoothTransition (-x - 2))

/-- The section of the model with weight `s` of the bump. -/
def modelSection (s : ℝ) (w : ℂ) : ℝ :=
  w.im ^ 2 + axisProfile w.re + s * saddleBump w

/-- The squared norm in coordinates. -/
theorem sq_norm_eq_re_im (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- The bump is its profile at the squared norm. -/
theorem saddleBump_eq_bumpProfile (w : ℂ) : saddleBump w = bumpProfile (‖w‖ ^ 2) :=
  rfl

/-- The bump profile is smooth. -/
theorem contDiff_bumpProfile : ContDiff ℝ ∞ bumpProfile :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))

/-- The bump profile lies between zero and one. -/
theorem bumpProfile_mem_Icc (S : ℝ) : bumpProfile S ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The bump profile is one up to a quarter. -/
theorem bumpProfile_eq_one {S : ℝ} (h : S ≤ 1 / 4) : bumpProfile S = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The slope of the bump as a function of the squared norm is at most `8/3`. -/
theorem abs_deriv_bumpProfile_le (S : ℝ) : |deriv bumpProfile S| ≤ 8 / 3 := by
  have h : HasDerivAt bumpProfile
      (deriv Real.smoothTransition (4 / 3 * (1 - S)) * (4 / 3 * -1)) S :=
    (Canon.hasDerivAt_smoothTransition _).comp S
      (((hasDerivAt_id' S).const_sub 1).const_mul (4 / 3 : ℝ))
  rw [h.deriv, abs_mul]
  norm_num
  have h0 := (Real.smoothTransition.monotone).deriv_nonneg (x := 4 / 3 * (1 - S))
  rw [abs_of_nonneg h0]
  linarith [Canon.deriv_smoothTransition_le_two (4 / 3 * (1 - S))]

/-- The axis profile is smooth. -/
theorem contDiff_axisProfile : ContDiff ℝ ∞ axisProfile :=
  (contDiff_id.pow 2).neg.mul (contDiff_const.sub (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.neg.sub contDiff_const))))

/-- Right of `-2` the axis profile is minus the square. -/
theorem axisProfile_of_ge {x : ℝ} (h : -2 ≤ x) : axisProfile x = -x ^ 2 := by
  simp [axisProfile, Real.smoothTransition.zero_of_nonpos (by linarith : -x - 2 ≤ 0)]

/-- Left of `-3` the axis profile is the square. -/
theorem axisProfile_of_le {x : ℝ} (h : x ≤ -3) : axisProfile x = x ^ 2 := by
  rw [axisProfile, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The axis profile is at least minus the square. -/
theorem neg_sq_le_axisProfile (x : ℝ) : -x ^ 2 ≤ axisProfile x := by
  have := mul_nonneg (sq_nonneg x) (Real.smoothTransition.nonneg (-x - 2))
  rw [axisProfile]
  linarith

/-- The axis profile is negative right of its zero `-5/2`, away from the origin. -/
theorem axisProfile_neg {x : ℝ} (h : -(5 / 2) < x) (h0 : x ≠ 0) : axisProfile x < 0 := by
  have h1 : Real.smoothTransition (-x - 2) < 1 / 2 := Canon.smoothTransition_lt_half (by linarith)
  have := mul_pos (pow_two_pos_of_ne_zero h0)
    (by linarith : 0 < 1 - 2 * Real.smoothTransition (-x - 2))
  rw [axisProfile]
  linarith

/-- The axis profile vanishes at `-5/2`. -/
theorem axisProfile_neg_five_halves : axisProfile (-(5 / 2)) = 0 := by
  rw [axisProfile, show (-(-(5 / 2)) - 2 : ℝ) = 1 / 2 by norm_num, Canon.smoothTransition_half]
  norm_num

/-- The axis profile falls at `-5/2` with slope `-25`. -/
theorem deriv_axisProfile_neg_five_halves : deriv axisProfile (-(5 / 2)) = -25 := by
  have hs : HasDerivAt (fun x : ℝ => Real.smoothTransition (-x - 2)) (2 * -1) (-(5 / 2)) :=
    Canon.smoothTransition_hasDerivAt_half.comp_of_eq (-(5 / 2) : ℝ)
      ((hasDerivAt_id' _).neg.sub_const 2) (by norm_num)
  have h : HasDerivAt axisProfile _ (-(5 / 2)) :=
    ((hasDerivAt_id' (-(5 / 2) : ℝ)).fun_pow 2).fun_neg.fun_mul
      ((hs.const_mul 2).const_sub 1)
  rw [h.deriv, show (-(-(5 / 2)) - 2 : ℝ) = 1 / 2 by norm_num, Canon.smoothTransition_half]
  norm_num

/-- The axis profile is positive left of `-5/2`. -/
theorem axisProfile_pos {x : ℝ} (h : x < -(5 / 2)) : 0 < axisProfile x := by
  have h1 : 1 / 2 < Real.smoothTransition (-x - 2) := by
    have := Canon.smoothTransition_lt_half (x := 1 - (-x - 2)) (by linarith)
    rw [Canon.smoothTransition_one_sub] at this
    linarith
  have := mul_pos (pow_two_pos_of_ne_zero (by linarith : x ≠ 0))
    (by linarith : 0 < 2 * Real.smoothTransition (-x - 2) - 1)
  rw [axisProfile]
  linarith

/-- Right of `-2` the slope of the axis profile is that of minus the square. -/
theorem deriv_axisProfile_of_gt {x : ℝ} (h : -2 < x) : deriv axisProfile x = -2 * x := by
  have e : axisProfile =ᶠ[𝓝 x] fun y => -y ^ 2 :=
    (eventually_gt_nhds h).mono fun y hy => axisProfile_of_ge hy.le
  rw [e.deriv_eq, ((hasDerivAt_id' x).fun_pow 2).fun_neg.deriv]
  ring

/-- The sections of the model are smooth. -/
theorem contDiff_modelSection (s : ℝ) : ContDiff ℝ ∞ (modelSection s) :=
  ((Complex.imCLM.contDiff.pow 2).add (contDiff_axisProfile.comp Complex.reCLM.contDiff)).add
    (contDiff_const.mul contDiff_saddleBump)

/-- Right of `-2` the sections of the model are those of the standard saddle. -/
theorem modelSection_eq {s : ℝ} {w : ℂ} (h : -2 ≤ w.re) :
    modelSection s w = saddleForm w + s * saddleBump w := by
  rw [modelSection, axisProfile_of_ge h, saddleForm]
  ring

/-- The sections of the model are affine in the weight of the bump. -/
theorem modelSection_add (s s' : ℝ) (w : ℂ) :
    modelSection (s + s') w = modelSection s w + s' * saddleBump w := by
  simp only [modelSection]
  ring

/-- The differential of a section of the model. -/
theorem hasFDerivAt_modelSection (s : ℝ) (w : ℂ) :
    HasFDerivAt (modelSection s)
      ((2 * w.im) • Complex.imCLM + deriv axisProfile w.re • Complex.reCLM +
        s • (deriv bumpProfile (‖w‖ ^ 2) • (2 • innerSL ℝ w))) w := by
  have h1 : HasFDerivAt (fun w : ℂ => w.im ^ 2) ((2 * w.im) • Complex.imCLM) w := by
    simpa using (Complex.imCLM.hasFDerivAt (x := w)).pow 2
  have h2 : HasFDerivAt (fun w : ℂ => axisProfile w.re)
      (deriv axisProfile w.re • Complex.reCLM) w :=
    ((contDiff_axisProfile.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt w
      Complex.reCLM.hasFDerivAt
  have h3 : HasFDerivAt saddleBump (deriv bumpProfile (‖w‖ ^ 2) • (2 • innerSL ℝ w)) w :=
    ((contDiff_bumpProfile.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt w
      (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  exact (h1.add h2).add (h3.const_mul s)

/-- The derivative across the axis. -/
theorem fderiv_modelSection_I (s : ℝ) (w : ℂ) :
    fderiv ℝ (modelSection s) w Complex.I = 2 * w.im * (1 + s * deriv bumpProfile (‖w‖ ^ 2)) := by
  rw [(hasFDerivAt_modelSection s w).fderiv]
  simp [Complex.inner, two_nsmul]
  ring

/-- The derivative along the axis. -/
theorem fderiv_modelSection_one (s : ℝ) (w : ℂ) :
    fderiv ℝ (modelSection s) w 1 =
      deriv axisProfile w.re + 2 * w.re * (s * deriv bumpProfile (‖w‖ ^ 2)) := by
  rw [(hasFDerivAt_modelSection s w).fderiv]
  simp [Complex.inner, two_nsmul]
  ring

/-- With small weight the bump is dominated by the saddle. -/
theorem abs_mul_deriv_bumpProfile_lt {s : ℝ} (hs : |s| ≤ 1 / 100) (S : ℝ) :
    |s * deriv bumpProfile S| < 1 / 10 := by
  rw [abs_mul]
  nlinarith [abs_nonneg s, abs_nonneg (deriv bumpProfile S), abs_deriv_bumpProfile_le S]

/-- Right of `-2` the section has its only critical point at the saddle. -/
theorem eq_zero_of_fderiv_modelSection {s : ℝ} (hs : |s| ≤ 1 / 100) {w : ℂ} (hw : -2 < w.re)
    (h : fderiv ℝ (modelSection s) w = 0) : w = 0 := by
  have hb := abs_lt.1 (abs_mul_deriv_bumpProfile_lt hs (‖w‖ ^ 2))
  have h1 := fderiv_modelSection_one s w
  have h2 := fderiv_modelSection_I s w
  rw [h, deriv_axisProfile_of_gt hw] at h1
  rw [h] at h2
  simp only [zero_apply] at h1 h2
  have e1 : w.re * (-1 + s * deriv bumpProfile (‖w‖ ^ 2)) = 0 := by linarith
  have e2 : w.im = 0 := by
    rcases mul_eq_zero.1 h2.symm with h | h
    · linarith
    · linarith
  refine Complex.ext ?_ e2
  rcases mul_eq_zero.1 e1 with h | h
  · exact h
  · linarith

/-- **The zeros of the top section near the saddle are the two branches.** -/
theorem exists_branch : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g 0 = 1 / 10 ∧
    (∀ y, |y| ≤ g y ∧ 1 / 10 ≤ g y ∧ g y ≤ |y| + 1 / 10) ∧
    (∀ y y', y ^ 2 ≤ y' ^ 2 → g y ^ 2 + y ^ 2 ≤ g y' ^ 2 + y' ^ 2) ∧
    ∀ w : ℂ, -2 ≤ w.re → (modelSection (1 / 100) w = 0 ↔ |w.re| = g w.im) ∧
      (modelSection (1 / 100) w < 0 ↔ g w.im < |w.re|) := by
  set X : ℝ → ℝ := fun S => -(1 / 100) * bumpProfile S with hXdef
  have hX : ContDiff ℝ ∞ X := contDiff_const.mul contDiff_bumpProfile
  have hsmall : ∀ S, ‖fderiv ℝ X S‖₊ ≤ 1 / 2 := fun S => by
    have hd : deriv X S = -(1 / 100) * deriv bumpProfile S :=
      deriv_const_mul _ (contDiff_bumpProfile.differentiable (by simp) _)
    rw [← NNReal.coe_le_coe, coe_nnnorm, ← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs, hd]
    push_cast
    linarith [abs_mul_deriv_bumpProfile_lt (s := -(1 / 100)) (by norm_num) S]
  obtain ⟨F, U, hF, hU, hUF, hFU, -, hF1, -⟩ := Canon.exists_isotopy_of_small hX hsmall
  have hmono : StrictMono (F 1) := by
    refine strictMono_of_deriv_pos fun S => ?_
    have hd : deriv (F 1) S = 1 + deriv X S := by
      rw [funext hF1]
      exact ((hasDerivAt_id' S).add (hX.differentiable (by simp) S).hasDerivAt).deriv
    have h : ‖fderiv ℝ X S‖ ≤ 1 / 2 := by exact_mod_cast hsmall S
    rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs] at h
    linarith [(abs_le.1 h).1]
  set S₀ : ℝ → ℝ := fun y => U 1 (2 * y ^ 2) with hS₀def
  have hS₀ : ∀ y, S₀ y - y ^ 2 = y ^ 2 + 1 / 100 * bumpProfile (S₀ y) := fun y => by
    have := hF1 (S₀ y)
    rw [hS₀def] at this ⊢
    simp only [hFU, hXdef] at this ⊢
    linarith
  have hpos : ∀ y, 0 < S₀ y - y ^ 2 := fun y => by
    rw [hS₀]
    rcases eq_or_ne y 0 with rfl | hy
    · have hS := hS₀ 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_add]
        at hS ⊢
      have : bumpProfile (S₀ 0) = 1 := bumpProfile_eq_one (by
        linarith [(bumpProfile_mem_Icc (S₀ 0)).2])
      rw [this]
      norm_num
    · linarith [pow_two_pos_of_ne_zero hy, (bumpProfile_mem_Icc (S₀ y)).1]
  have hg : ContDiff ℝ ∞ fun y => Real.sqrt (S₀ y - y ^ 2) :=
    ((hU.comp (contDiff_const.prodMk (contDiff_const.mul (contDiff_id.pow 2)))).sub
      (contDiff_id.pow 2)).sqrt fun y => (hpos y).ne'
  refine ⟨fun y => Real.sqrt (S₀ y - y ^ 2), hg, ?_, fun y => ?_, fun y y' h => ?_, fun w hw => ?_⟩
  · have hS := hS₀ 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_add] at hS
    have : bumpProfile (S₀ 0) = 1 := bumpProfile_eq_one (by
      linarith [(bumpProfile_mem_Icc (S₀ 0)).2])
    show Real.sqrt (S₀ 0 - 0 ^ 2) = _
    rw [hS₀ 0, this, show ((0 : ℝ) ^ 2 + 1 / 100 * 1) = (1 / 10) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · simp only
    obtain ⟨b0, b1⟩ := bumpProfile_mem_Icc (S₀ y)
    refine ⟨?_, ?_, ?_⟩
    · rw [← Real.sqrt_sq_eq_abs, hS₀]
      exact Real.sqrt_le_sqrt (by linarith)
    · rw [hS₀]
      refine Real.le_sqrt_of_sq_le ?_
      rcases le_or_gt (1 / 100) (y ^ 2) with h | h
      · norm_num
        linarith
      · rw [bumpProfile_eq_one (by linarith [hS₀ y])]
        norm_num
        linarith [sq_nonneg y]
    · rw [Real.sqrt_le_iff, hS₀]
      refine ⟨by positivity, ?_⟩
      nlinarith [sq_abs y, abs_nonneg y]
  · simp only [Real.sq_sqrt (hpos _).le, sub_add_cancel]
    refine hmono.le_iff_le.1 ?_
    simp only [hS₀def, hFU]
    linarith
  · have e : modelSection (1 / 100) w =
        2 * w.im ^ 2 - F 1 (‖w‖ ^ 2) := by
      rw [modelSection_eq hw, hF1, saddleForm, saddleBump_eq_bumpProfile, sq_norm_eq_re_im]
      simp only [hXdef]
      ring
    have e' : ‖w‖ ^ 2 - S₀ w.im = |w.re| ^ 2 - Real.sqrt (S₀ w.im - w.im ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (hpos _).le, sq_abs, sq_norm_eq_re_im]
      ring
    have hh : F 1 (S₀ w.im) = 2 * w.im ^ 2 := hFU _ _
    have hs := Real.sqrt_nonneg (S₀ w.im - w.im ^ 2)
    rw [e, sub_eq_zero, sub_neg, ← hh]
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩
    · exact (sq_eq_sq₀ (abs_nonneg _) hs).1 (by linarith [hmono.injective h])
    · simp only at h
      rw [show S₀ w.im = ‖w‖ ^ 2 by rw [h] at e'; linarith]
    · rw [hmono.lt_iff_lt, ← pow_lt_pow_iff_left₀ hs (abs_nonneg _) two_ne_zero]
      constructor <;> intro h <;> linarith

end HandleCalculus.Gamma4

end
