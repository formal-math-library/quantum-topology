/-
The parameters of strips that are straight in thin tubes.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The parameters of strips with straight ends

The radius of a tube that is thinned to the radius `η` grows like `endRate η`.  A strip that is
straight in the thinner tube follows this function near its ends.

## Main definitions

* `HalfTwist.endRate η`: the radius in a thinned tube.

## Main results

* `HalfTwist.exists_fall`: a function that falls from one to zero and ends in this way.
* `HalfTwist.exists_climb`: a function that climbs from zero to one, begins and ends in this way.
-/

open Set Function Filter
open scoped ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

/-- The radius in a tube that is thinned to the radius `η`. -/
def endRate (η x : ℝ) : ℝ := η * (x / √(1 + x ^ 2))

variable {η : ℝ}

/-- The map of the plane onto a disc. -/
theorem univBall_apply (hη : 0 < η) (w : ℂ) : OpenPartialHomeomorph.univBall (0 : ℂ) η w =
    η • ((√(1 + ‖w‖ ^ 2))⁻¹ • w) := by
  have h1 : OpenPartialHomeomorph.univBall (0 : ℂ) η w = η • ((√(1 + ‖w‖ ^ 2))⁻¹ • w) + 0 := by
    rw [OpenPartialHomeomorph.univBall, dif_pos hη]
    rfl
  rw [h1, add_zero]

/-- The function `endRate` describes thinned tubes. -/
theorem univBall_ofReal (hη : 0 < η) (x : ℝ) :
    OpenPartialHomeomorph.univBall (0 : ℂ) η (x : ℂ) = (endRate η x : ℝ) := by
  rw [univBall_apply hη, Complex.norm_real, Real.norm_eq_abs, sq_abs, endRate, Complex.real_smul,
    Complex.real_smul]
  push_cast
  ring

/-- The root in the denominator. -/
theorem sqrt_one_add_sq_pos (x : ℝ) : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)

theorem contDiff_endRate : ContDiff ℝ ∞ (endRate η) :=
  contDiff_const.mul (contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun x => by
    positivity) fun x => (sqrt_one_add_sq_pos x).ne')

theorem exists_hasDerivAt_endRate (hη : 0 < η) (x : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (endRate η) d x := by
  have h0 := sqrt_one_add_sq_pos x
  have h1 : HasDerivAt (fun x : ℝ => √(1 + x ^ 2)) (x / √(1 + x ^ 2)) x := by
    refine ((((hasDerivAt_id x).fun_pow 2).const_add 1).sqrt (by
      simp only [id]; positivity)).congr_deriv ?_
    simp only [id]
    field_simp
    norm_num
  refine ⟨_, ?_, ((hasDerivAt_id x).fun_div h1 h0.ne').const_mul η⟩
  have h2 : √(1 + x ^ 2) * √(1 + x ^ 2) = 1 + x ^ 2 := Real.mul_self_sqrt (by positivity)
  refine mul_pos hη (div_pos ?_ (by positivity))
  rw [one_mul, id, ← mul_div_assoc, sub_pos, div_lt_iff₀ h0, h2]
  nlinarith

theorem abs_endRate_lt (hη : 0 < η) (x : ℝ) : |endRate η x| < η := by
  have h0 := sqrt_one_add_sq_pos x
  rw [endRate, abs_mul, abs_of_pos hη, abs_div, abs_of_pos h0]
  refine mul_lt_of_lt_one_right hη ((div_lt_one h0).2 (Real.lt_sqrt_of_sq_lt ?_))
  rw [sq_abs]
  linarith

theorem endRate_zero : endRate η 0 = 0 := by
  rw [endRate, zero_div, mul_zero]

theorem endRate_neg (x : ℝ) : endRate η (-x) = -endRate η x := by
  rw [endRate, endRate, neg_sq, neg_div, mul_neg]

theorem endRate_pos (hη : 0 < η) {x : ℝ} (hx : 0 < x) : 0 < endRate η x :=
  mul_pos hη (div_pos hx (sqrt_one_add_sq_pos x))

/-- **A function that falls from one to zero** and ends like the radius of a thinned tube. -/
theorem exists_fall (hη : 0 < η) (hη1 : η ≤ 1) : ∃ A : ℝ → ℝ, ContDiff ℝ ∞ A ∧
    (∀ s < 1, 0 < A s) ∧ (∀ s ≤ 1 / 8, A s = 1) ∧ (∀ s, 7 / 8 ≤ s → A s = endRate η (1 - s)) ∧
    (∀ s ≤ 1, ∃ d ≤ 0, HasDerivAt A d s ∧ (1 / 8 < s → d < 0)) ∧ 1 / 2 ≤ A (3 / 4) := by
  let T := Real.smoothTransition
  have hT : ContDiff ℝ ∞ T := Real.smoothTransition.contDiff
  have hT0 : ∀ x, 0 ≤ T x := Real.smoothTransition.nonneg
  have hT1 : ∀ x, T x ≤ 1 := Real.smoothTransition.le_one
  have hTm : Monotone T := Real.smoothTransition.monotone
  let S : ℝ → ℝ := fun s => T (8 * (7 / 8 - s)) * (1 - T (s - 1 / 8) / 2)
  have hS : ContDiff ℝ ∞ S := (hT.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))).mul
    (contDiff_const.sub ((hT.comp (contDiff_id.sub contDiff_const)).div_const 2))
  have hSm : Antitone S := fun s t hst => mul_le_mul (hTm (by linarith))
    (by linarith [hTm (show s - 1 / 8 ≤ t - 1 / 8 by linarith)])
    (by linarith [hT1 (t - 1 / 8)]) (hT0 _)
  have hS0 : ∀ s, 0 ≤ S s := fun s => mul_nonneg (hT0 _) (by linarith [hT1 (s - 1 / 8)])
  have hS1 : ∀ s, S s ≤ 1 := fun s =>
    mul_le_one₀ (hT1 _) (by linarith [hT1 (s - 1 / 8)]) (by linarith [hT0 (s - 1 / 8)])
  have hSlt : ∀ s, 1 / 8 < s → S s < 1 := fun s hs => by
    have h1 : 0 < T (s - 1 / 8) := Real.smoothTransition.pos_of_pos (by linarith)
    exact mul_lt_one_of_nonneg_of_lt_one_right (hT1 _) (by linarith [hT1 (s - 1 / 8)]) (by linarith)
  have he1 : ∀ x, endRate η x < 1 := fun x => ((abs_lt.1 (abs_endRate_lt hη x)).2).trans_le hη1
  refine ⟨fun s => S s + (1 - S s) * endRate η (1 - s), hS.add ((contDiff_const.sub hS).mul
    (contDiff_endRate.comp (contDiff_const.sub contDiff_id))), fun s hs => ?_, fun s hs => ?_,
    fun s hs => ?_, fun s hs => ?_, ?_⟩
  · have h1 := endRate_pos hη (sub_pos.2 hs)
    have h2 := mul_nonneg (hS0 s) (sub_pos.2 (he1 (1 - s))).le
    show 0 < S s + (1 - S s) * endRate η (1 - s)
    linarith
  · have h1 : S s = 1 := by
      show T _ * (1 - T _ / 2) = 1
      rw [show T (8 * (7 / 8 - s)) = 1 from Real.smoothTransition.one_of_one_le (by linarith),
        show T (s - 1 / 8) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)]
      norm_num
    simp only [h1, sub_self, zero_mul, add_zero]
  · have h1 : S s = 0 := by
      show T _ * (1 - T _ / 2) = 0
      rw [show T (8 * (7 / 8 - s)) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith),
        zero_mul]
    simp only [h1, sub_zero, one_mul, zero_add]
  · obtain ⟨d, hd, he⟩ := exists_hasDerivAt_endRate hη (1 - s)
    have hd' : HasDerivAt S (deriv S s) s := (hS.differentiable (by simp) s).hasDerivAt
    have hS' : deriv S s ≤ 0 := hSm.deriv_nonpos
    have h1 : deriv S s * (1 - endRate η (1 - s)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hS' (sub_pos.2 (he1 _)).le
    have h2 : deriv S s + (-deriv S s * endRate η (1 - s) + (1 - S s) * (d * -1)) =
      deriv S s * (1 - endRate η (1 - s)) - (1 - S s) * d := by ring
    refine ⟨_, ?_, hd'.fun_add ((hd'.const_sub 1).fun_mul
      (he.comp s ((hasDerivAt_id s).const_sub 1))), fun h3 => ?_⟩
    · rw [h2]
      linarith [mul_nonneg (sub_nonneg.2 (hS1 s)) hd.le]
    · rw [h2]
      linarith [mul_pos (sub_pos.2 (hSlt s h3)) hd]
  · have h1 : 1 / 2 ≤ S (3 / 4) := by
      show 1 / 2 ≤ T _ * (1 - T _ / 2)
      rw [show T (8 * (7 / 8 - 3 / 4)) = 1 from Real.smoothTransition.one_of_one_le (by norm_num)]
      linarith [hT1 (3 / 4 - 1 / 8)]
    have h2 := mul_nonneg (sub_nonneg.2 (hS1 (3 / 4)))
      (endRate_pos hη (show (0 : ℝ) < 1 - 3 / 4 by norm_num)).le
    show 1 / 2 ≤ S (3 / 4) + (1 - S (3 / 4)) * endRate η (1 - 3 / 4)
    linarith

/-- A function that begins like the radius of a thinned tube and is the identity from `β / 2` on. -/
theorem exists_start (hη : 0 < η) (hη1 : η ≤ 1) {β : ℝ} (hβ : 0 < β) : ∃ r : ℝ → ℝ,
    ContDiff ℝ ∞ r ∧ (∀ s, ∃ d, 0 < d ∧ HasDerivAt r d s) ∧ (∀ s ≤ β / 4, r s = endRate η s) ∧
    ∀ s, β / 2 ≤ s → r s = s := by
  let S : ℝ → ℝ := fun s => Real.smoothTransition (4 / β * s - 1)
  have hS : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hSm : Monotone S := fun s t hst => Real.smoothTransition.monotone
    (sub_le_sub_right (mul_le_mul_of_nonneg_left hst (by positivity)) 1)
  have hS0 : ∀ s, 0 ≤ S s := fun s => Real.smoothTransition.nonneg _
  have hS1 : ∀ s, S s ≤ 1 := fun s => Real.smoothTransition.le_one _
  have hSz : ∀ s ≤ β / 4, S s = 0 := fun s hs => Real.smoothTransition.zero_of_nonpos (by
    rw [div_mul_eq_mul_div, sub_nonpos, div_le_one hβ]
    linarith)
  have hSo : ∀ s, β / 2 ≤ s → S s = 1 := fun s hs => Real.smoothTransition.one_of_one_le (by
    rw [div_mul_eq_mul_div, le_sub_iff_add_le, le_div_iff₀ hβ]
    linarith)
  refine ⟨fun s => (1 - S s) * endRate η s + S s * s,
    ((contDiff_const.sub hS).mul contDiff_endRate).add (hS.mul contDiff_id), fun s => ?_,
    fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨d, hd, he⟩ := exists_hasDerivAt_endRate hη s
    have h1 : HasDerivAt S (deriv S s) s := (hS.differentiable (by simp) s).hasDerivAt
    have h2 : 0 ≤ deriv S s := hSm.deriv_nonneg
    refine ⟨_, ?_, ((h1.const_sub 1).fun_mul he).fun_add (h1.fun_mul (hasDerivAt_id s))⟩
    have h3 : 0 ≤ deriv S s * (s - endRate η s) := by
      rcases le_or_gt s 0 with h3 | h3
      · have h4 : deriv S s = 0 := by
          refine (EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_).trans (deriv_const s 0)
          filter_upwards [Iio_mem_nhds (show s < β / 4 by linarith)] with x hx
          exact hSz x (le_of_lt hx)
        rw [h4, zero_mul]
      · refine mul_nonneg h2 (sub_nonneg.2 ?_)
        have h4 : 1 ≤ √(1 + s ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
        calc η * (s / √(1 + s ^ 2)) ≤ 1 * (s / 1) := by gcongr
          _ = s := by ring
    have h4 : 0 < (1 - S s) * d + S s := by
      rcases (hS0 s).eq_or_lt with h5 | h5
      · rw [← h5]
        linarith
      · linarith [mul_nonneg (sub_nonneg.2 (hS1 s)) hd.le]
    linarith
  · simp only [hSz s hs, sub_zero, one_mul, zero_mul, add_zero]
  · simp only [hSo s hs, sub_self, zero_mul, one_mul, zero_add]

/-- **A function that climbs from zero to one**, begins and ends like the radius of a thinned
tube, and is the identity between. -/
theorem exists_climb {η₀ η₁ β : ℝ} (h₀ : 0 < η₀) (h₀' : η₀ ≤ 1) (h₁ : 0 < η₁) (h₁' : η₁ ≤ 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1) : ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧
    (∀ s, ∃ d, 0 < d ∧ HasDerivAt r d s) ∧ (∀ s ≤ β / 4, r s = endRate η₀ s) ∧
    (∀ s, 1 - β / 4 ≤ s → r s = 1 - endRate η₁ (1 - s)) ∧
    ∀ s ∈ Icc (β / 2) (1 - β / 2), r s = s := by
  obtain ⟨r, hr, hrd, hrz, hri⟩ := exists_start h₀ h₀' hβ
  obtain ⟨q, hq, hqd, hqz, hqi⟩ := exists_start h₁ h₁' hβ
  have hmono : StrictMono r := strictMono_of_deriv_pos fun s => by
    obtain ⟨d, hd, h⟩ := hrd s
    rwa [h.deriv]
  -- near the end `0` the second function is the identity
  have hlow : ∀ s ≤ β / 2, 1 - q (1 - r s) = r s := fun s hs => by
    have h1 : r s ≤ β / 2 := (hmono.monotone hs).trans_eq (hri _ le_rfl)
    rw [hqi _ (by linarith), sub_sub_cancel]
  refine ⟨fun s => 1 - q (1 - r s), contDiff_const.sub (hq.comp (contDiff_const.sub hr)),
    fun s => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨d, hd, h⟩ := hrd s
    obtain ⟨e, he, h'⟩ := hqd (1 - r s)
    refine ⟨_, ?_, (h'.comp s (h.const_sub 1)).const_sub 1⟩
    rw [mul_neg, neg_neg]
    exact mul_pos he hd
  · rw [← hrz s hs]
    exact hlow s (by linarith)
  · show 1 - q (1 - r s) = _
    rw [hri s (by linarith), hqz _ (by linarith)]
  · show 1 - q (1 - r s) = _
    rw [hri s hs.1, hqi _ (by linarith [hs.2]), sub_sub_cancel]

end FurtherProofs.ContactClass.HalfTwist
