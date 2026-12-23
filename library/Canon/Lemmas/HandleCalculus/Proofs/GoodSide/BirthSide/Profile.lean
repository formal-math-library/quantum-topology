/-
The profile of the pit dug into the new side of a birth.
-/
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The pit

`birthPit` is a smooth function, not positive and zero outside `(-7/4, -1/100)`, such that the
derivative of `h ↦ h + birthPit h` vanishes only at `-3/4` and at `-1/25`: a maximum, then a
minimum.  Between the two blends with zero it is `pitCubic h - h`.

## Main definitions and results

* `HandleCalculus.BirthSide.birthPit`;
* `HandleCalculus.BirthSide.eq_of_deriv_birthPit_eq_neg_one`: the zeros of the derivative.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace HandleCalculus.BirthSide

open Canon (deriv_smoothTransition_le_two)

/-- The cubic with derivative `100/171 (h + 3/4) (h + 1/25)` which is `-7/4` at `-7/4`. -/
def pitCubic (h : ℝ) : ℝ :=
  -7 / 4 + 100 / 171 * (h ^ 3 / 3 + 79 / 200 * h ^ 2 + 3 / 100 * h -
    ((-7 / 4) ^ 3 / 3 + 79 / 200 * (-7 / 4) ^ 2 + 3 / 100 * (-7 / 4)))

/-- The derivative of the cubic. -/
def pitSlope (h : ℝ) : ℝ := 100 / 171 * ((h + 3 / 4) * (h + 1 / 25))

/-- One on `[-13/8, -2/75]`, zero outside `(-7/4, -1/100)`. -/
def pitPlateau (h : ℝ) : ℝ :=
  smoothTransition (8 * (h + 7 / 4)) * smoothTransition (60 * (-1 / 100 - h))

/-- The pit. -/
def birthPit (h : ℝ) : ℝ := pitPlateau h * (pitCubic h - h)

theorem hasDerivAt_pitCubic (h : ℝ) : HasDerivAt pitCubic (pitSlope h) h := by
  have h2 := (hasDerivAt_id h).pow 2
  have h3 := (hasDerivAt_id h).pow 3
  refine ((((h3.div_const 3).add (h2.const_mul (79 / 200))).add
    ((hasDerivAt_id h).const_mul (3 / 100))).sub_const _).const_mul (100 / 171 : ℝ)
    |>.const_add (-7 / 4) |>.congr_deriv ?_
  simp [pitSlope]
  ring

theorem hasDerivAt_pitSlope (h : ℝ) :
    HasDerivAt pitSlope (100 / 171 * (2 * h + 79 / 100)) h := by
  refine ((((hasDerivAt_id h).add_const (3 / 4 : ℝ)).mul
    ((hasDerivAt_id h).add_const (1 / 25 : ℝ))).const_mul (100 / 171 : ℝ)).congr_deriv ?_
  simp
  ring

theorem contDiff_pitCubic : ContDiff ℝ ∞ pitCubic := by unfold pitCubic; fun_prop

theorem contDiff_pitPlateau : ContDiff ℝ ∞ pitPlateau :=
  (smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const))).mul
    (smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

theorem contDiff_birthPit : ContDiff ℝ ∞ birthPit :=
  contDiff_pitPlateau.mul (contDiff_pitCubic.sub contDiff_id)

theorem pitPlateau_mem (h : ℝ) : pitPlateau h ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

theorem pitPlateau_eq_zero {h : ℝ} (hh : h ∉ Ioo (-7 / 4 : ℝ) (-1 / 100)) : pitPlateau h = 0 := by
  rcases le_or_gt h (-7 / 4) with h' | h'
  · rw [pitPlateau, smoothTransition.zero_of_nonpos (x := 8 * (h + 7 / 4)) (by linarith), zero_mul]
  · rw [pitPlateau, smoothTransition.zero_of_nonpos (x := 60 * (-1 / 100 - h))
      (by have := not_lt.1 fun hlt => hh ⟨h', hlt⟩; linarith), mul_zero]

theorem pitPlateau_eq_one {h : ℝ} (hh : h ∈ Icc (-13 / 8 : ℝ) (-2 / 75)) : pitPlateau h = 1 := by
  rw [pitPlateau, smoothTransition.one_of_one_le (by linarith [hh.1]),
    smoothTransition.one_of_one_le (by linarith [hh.2]), one_mul]

/-- The cubic lies below the identity on the support of the pit. -/
theorem pitCubic_le {h : ℝ} (hh : h ∈ Icc (-7 / 4 : ℝ) 0) : pitCubic h ≤ h := by
  have e : pitCubic h - h = 100 / 171 * (h + 7 / 4) *
      ((h + 7 / 4) ^ 2 / 3 - 271 / 200 * (h + 7 / 4)) := by
    unfold pitCubic; ring
  have h1 : 0 ≤ h + 7 / 4 := by linarith [hh.1]
  have h2 : (h + 7 / 4) ^ 2 / 3 - 271 / 200 * (h + 7 / 4) ≤ 0 := by nlinarith [hh.2]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100 / 171) h1) h2]

/-- The pit is not positive. -/
theorem birthPit_nonpos (h : ℝ) : birthPit h ≤ 0 := by
  by_cases hh : h ∈ Ioo (-7 / 4 : ℝ) (-1 / 100)
  · exact mul_nonpos_of_nonneg_of_nonpos (pitPlateau_mem h).1
      (sub_nonpos.2 (pitCubic_le ⟨hh.1.le, by linarith [hh.2]⟩))
  · simp [birthPit, pitPlateau_eq_zero hh]

/-- The pit is zero outside its interval. -/
theorem birthPit_eq_zero {h : ℝ} (hh : h ∉ Ioo (-7 / 4 : ℝ) (-1 / 100)) : birthPit h = 0 := by
  simp [birthPit, pitPlateau_eq_zero hh]

/-- Where the pit is zero so is its derivative. -/
theorem deriv_birthPit_eq_zero {h : ℝ} (hh : birthPit h = 0) : deriv birthPit h = 0 :=
  IsLocalMax.deriv_eq_zero (Eventually.of_forall fun z => by rw [hh]; exact birthPit_nonpos z)

/-- On the middle interval the pit is the cubic less the identity. -/
theorem birthPit_eq {h : ℝ} (hh : h ∈ Icc (-13 / 8 : ℝ) (-2 / 75)) :
    birthPit h = pitCubic h - h := by
  rw [birthPit, pitPlateau_eq_one hh, one_mul]

/-- The derivatives on the middle interval. -/
theorem deriv_birthPit {h : ℝ} (hh : h ∈ Ioo (-13 / 8 : ℝ) (-2 / 75)) :
    deriv birthPit h = pitSlope h - 1 ∧
      deriv (deriv birthPit) h = 100 / 171 * (2 * h + 79 / 100) := by
  have hev : ∀ z ∈ Ioo (-13 / 8 : ℝ) (-2 / 75), deriv birthPit z = pitSlope z - 1 := fun z hz => by
    refine (((hasDerivAt_pitCubic z).sub (hasDerivAt_id z)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [isOpen_Ioo.mem_nhds hz] with u hu
    exact birthPit_eq (Ioo_subset_Icc_self hu)
  refine ⟨hev h hh, ?_⟩
  have he : deriv birthPit =ᶠ[𝓝 h] fun z => pitSlope z - 1 :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hh) hev
  rw [he.deriv_eq]
  exact ((hasDerivAt_pitSlope h).sub_const 1).deriv

/-- **The only zeros** of the derivative of `h + birthPit h` are `-3/4` and `-1/25`. -/
theorem eq_of_deriv_birthPit_eq_neg_one {h : ℝ} (hz : deriv birthPit h = -1) :
    h = -3 / 4 ∨ h = -1 / 25 := by
  by_cases hh : h ∈ Ioo (-7 / 4 : ℝ) (-1 / 100)
  swap
  · rw [deriv_birthPit_eq_zero (birthPit_eq_zero hh)] at hz
    norm_num at hz
  by_cases hm : h ∈ Ioo (-13 / 8 : ℝ) (-2 / 75)
  · rw [(deriv_birthPit hm).1, pitSlope] at hz
    have : (h + 3 / 4) * (h + 1 / 25) = 0 := by linarith
    rcases mul_eq_zero.1 this with e | e
    exacts [.inl (by linarith), .inr (by linarith)]
  exfalso
  have hd := ((contDiff_pitPlateau.differentiable (by simp) h).hasDerivAt.mul
    ((hasDerivAt_pitCubic h).sub (hasDerivAt_id h)))
  have hd' : deriv birthPit h = deriv pitPlateau h * (pitCubic h - h) +
      pitPlateau h * (pitSlope h - 1) := hd.deriv
  obtain ⟨ha, hb⟩ := pitPlateau_mem h
  rcases le_or_gt h (-13 / 8) with hl | hl
  · -- the left blend
    have hu := deriv_smoothTransition_le_two (8 * (h + 7 / 4))
    have e : deriv pitPlateau h = deriv smoothTransition (8 * (h + 7 / 4)) * 8 := by
      have h1 : HasDerivAt (fun z => smoothTransition (8 * (z + 7 / 4)))
          (deriv smoothTransition (8 * (h + 7 / 4)) * 8) h :=
        ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp h
          (by simpa using ((hasDerivAt_id h).add_const (7 / 4 : ℝ)).const_mul (8 : ℝ))
      refine (h1.congr_of_eventuallyEq ?_).deriv
      filter_upwards [eventually_lt_nhds (show h < -1 by linarith)] with z hz'
      rw [pitPlateau, smoothTransition.one_of_one_le (x := 60 * (-1 / 100 - z)) (by linarith),
        mul_one]
    have hC : 8 / 10 ≤ pitSlope h ∧ pitSlope h ≤ 1 := by
      unfold pitSlope
      constructor <;> nlinarith [hh.1]
    have hD : -(1 / 40) ≤ pitCubic h - h := by
      have e' : pitCubic h - h = 100 / 171 * (h + 7 / 4) *
          ((h + 7 / 4) ^ 2 / 3 - 271 / 200 * (h + 7 / 4)) := by
        unfold pitCubic; ring
      rw [e']
      nlinarith [hh.1, sq_nonneg (h + 7 / 4), pow_nonneg (show 0 ≤ h + 7 / 4 by linarith [hh.1]) 3,
        mul_le_mul (show h + 7 / 4 ≤ 1 / 8 by linarith) (show h + 7 / 4 ≤ 1 / 8 by linarith)
          (by linarith [hh.1]) (by norm_num)]
    have h3 : -(4 / 10) ≤ deriv pitPlateau h * (pitCubic h - h) := by
      rw [e]
      nlinarith [mul_le_mul_of_nonpos_right hu
        (sub_nonpos.2 (pitCubic_le ⟨hh.1.le, by linarith⟩))]
    nlinarith [mul_le_mul_of_nonneg_right hb (show (0 : ℝ) ≤ 1 - pitSlope h by linarith [hC.2])]
  · -- the right blend
    have hr : -2 / 75 ≤ h := not_lt.1 fun hlt => hm ⟨hl, hlt⟩
    have e : deriv pitPlateau h = deriv smoothTransition (60 * (-1 / 100 - h)) * -60 := by
      have h1 : HasDerivAt (fun z => smoothTransition (60 * (-1 / 100 - z)))
          (deriv smoothTransition (60 * (-1 / 100 - h)) * -60) h :=
        ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp h
          (by simpa using ((hasDerivAt_id h).const_sub (-1 / 100 : ℝ)).const_mul (60 : ℝ))
      refine (h1.congr_of_eventuallyEq ?_).deriv
      filter_upwards [eventually_gt_nhds (show -1 < h by linarith)] with z hz'
      rw [pitPlateau, smoothTransition.one_of_one_le (x := 8 * (z + 7 / 4)) (by linarith),
        one_mul]
    have h3 : 0 ≤ deriv pitPlateau h * (pitCubic h - h) := by
      rw [e]
      nlinarith [mul_nonneg (smoothTransition.monotone.deriv_nonneg (x := 60 * (-1 / 100 - h)))
        (sub_nonneg.2 (pitCubic_le ⟨hh.1.le, by linarith [hh.2]⟩))]
    have hC : 0 < pitSlope h :=
      mul_pos (by norm_num) (mul_pos (by linarith) (by linarith))
    rcases ha.eq_or_lt with h0 | h0
    · nlinarith
    · nlinarith [mul_pos h0 hC]

/-- The pit and its slope where the axis is crossed by the transition. -/
theorem birthPit_middle {h : ℝ} (hh : h ∈ Icc (-2 / 3 : ℝ) (-3 / 8)) :
    birthPit h ≤ -1 / 2 ∧ deriv birthPit h ∈ Icc (-3 / 2 : ℝ) (-1) := by
  have hm : h ∈ Ioo (-13 / 8 : ℝ) (-2 / 75) := ⟨by linarith [hh.1], by linarith [hh.2]⟩
  refine ⟨?_, ?_⟩
  · rw [birthPit_eq (Ioo_subset_Icc_self hm)]
    unfold pitCubic
    nlinarith [hh.1, hh.2, sq_nonneg (h + 2 / 3), sq_nonneg h,
      mul_nonneg (mul_nonneg (sub_nonneg.2 hh.1) (sub_nonneg.2 hh.2)) (neg_nonneg.2
        (show h ≤ 0 by linarith [hh.2]))]
  · rw [(deriv_birthPit hm).1, mem_Icc, pitSlope]
    constructor <;> nlinarith [mul_nonneg (show 0 ≤ h + 3 / 4 by linarith [hh.1])
      (show 0 ≤ -1 / 25 - h by linarith [hh.2]), sq_nonneg (2 * h + 79 / 100)]

end HandleCalculus.BirthSide

end
