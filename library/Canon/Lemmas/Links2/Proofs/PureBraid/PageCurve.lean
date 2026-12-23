/-
The loops through a pure braid turned into curves about an axis.
-/
import Canon.Lemmas.Links2.Proofs.PureBraid.ClosureSystem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Turning the loops through a pure braid about an axis

The loops that close a pure braid by return paths are joined to curves that turn about the first
axis, by a family of curves without common points or stationary points.

## Main definitions

* `Published2.Links.PureBraidClosure.pageCurve`: the family of curves.

## Main results

* `Published2.Links.PureBraidClosure.pageCurve_eq`: the curves have no common points.
* `Published2.Links.PureBraidClosure.deriv_pageCurve_ne_zero`: they have no stationary points.
-/

noncomputable section

open Set Function
open scoped Real ContDiff

namespace Published2.Links.PureBraidClosure

open Canon Canon.BraidWord Canon.BraidWord.PureLoop Canon.StrandSystem
open Canon.BraidWord.StrandLoop (step step_pos step_neg step_of_le contDiff_step)
open Canon.BraidGroup (toPerm ofWord)

/-- The first coordinate, towards the return path, of a point in a page: `C` is the cosine of the
angle and `d` the depth, turned in the weight `u` from a shift to a change of radius. -/
def pageX (u d C : ℝ) : ℝ := (1 - u) * (step C + d) + u * ((1 - d) * C)

/-- The sign of the first coordinate is that of the cosine, if the depth is zero or it is small and
the point lies on the side of the strands. -/
theorem pageX_sign {u d C S : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hCS : S ^ 2 + C ^ 2 = 1)
    (hd : d = 0 ∨ |d| ≤ 1 / 10 ∧ C < 0 ∧ |S| < 1 / 4) :
    (0 < C → 0 < pageX u d C) ∧ (C = 0 → pageX u d C = 0) ∧ (C < 0 → pageX u d C < 0) := by
  have hC1 : C ≤ 1 := by nlinarith
  have hC2 : -1 ≤ C := by nlinarith
  have h0 : step 0 = 0 := by
    have h := step_neg 0
    rw [neg_zero] at h
    linarith
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain rfl : d = 0 := hd.resolve_right fun h' => by linarith [h'.2.1]
    have hs := step_pos h hC1
    rw [pageX]
    rcases hu.1.eq_or_lt with h' | h'
    · rw [← h']; linarith
    · nlinarith [hu.2]
  · obtain rfl : d = 0 := hd.resolve_right fun h' => by linarith [h'.2.1]
    rw [pageX, h, h0]
    ring
  · rcases hd with rfl | ⟨hd, -, hS⟩
    · have hs := step_pos (neg_pos.2 h) (by linarith)
      rw [step_neg] at hs
      rw [pageX]
      rcases hu.1.eq_or_lt with h' | h'
      · rw [← h']; linarith
      · nlinarith [hu.2]
    · obtain ⟨h₁, h₂⟩ := abs_lt.1 hS
      obtain ⟨h₃, h₄⟩ := abs_le.1 hd
      have hC : 1 / 2 ≤ -C := by nlinarith
      have hs := step_of_le hC
      rw [step_neg] at hs
      rw [pageX, show step C = -1 by linarith]
      have h₅ : (1 - d) * C ≤ -(1 / 10) := by nlinarith
      rcases hu.2.eq_or_lt with h' | h'
      · rw [h']; linarith
      · nlinarith [hu.1]

/-- On the side of the strands the two coordinates determine the angle and the depth. -/
theorem eq_of_page_eq {u d d' C C' S S' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hd : |d| ≤ 1 / 10)
    (hd' : |d'| ≤ 1 / 10) (hC : C < 0) (hC' : C' < 0) (hCS : S ^ 2 + C ^ 2 = 1)
    (hCS' : S' ^ 2 + C' ^ 2 = 1)
    (ha : (1 - d) * (1 - u - u * C) = (1 - d') * (1 - u - u * C'))
    (hb : (1 - u * d) * S = (1 - u * d') * S') : C = C' ∧ S = S' ∧ d = d' := by
  have hq : ∀ {C : ℝ}, C < 0 → 0 < 1 - u - u * C := fun {C} hC => by
    rcases hu.2.eq_or_lt with h' | h'
    · rw [h']; linarith
    · linarith [mul_nonneg hu.1 (neg_pos.2 hC).le]
  have hm : ∀ {d : ℝ}, |d| ≤ 1 / 10 → 0 < 1 - u * d := fun {d} hd => by
    have h : |u * d| ≤ 1 * (1 / 10) := by
      rw [abs_mul, abs_of_nonneg hu.1]
      exact mul_le_mul hu.2 hd (abs_nonneg d) zero_le_one
    linarith [(abs_le.1 h).2]
  have key : ∀ {d d' C C' S S' : ℝ}, |d| ≤ 1 / 10 → |d'| ≤ 1 / 10 → C < 0 → C' < 0 →
      S ^ 2 + C ^ 2 = 1 → S' ^ 2 + C' ^ 2 = 1 →
      (1 - d) * (1 - u - u * C) = (1 - d') * (1 - u - u * C') →
      (1 - u * d) * S = (1 - u * d') * S' → ¬ S' ^ 2 < S ^ 2 := by
    intro d d' C C' S S' hd hd' hC hC' hCS hCS' ha hb hlt
    obtain ⟨h₁, h₂⟩ := abs_le.1 hd
    obtain ⟨h₃, h₄⟩ := abs_le.1 hd'
    have hCC : C' < C := by
      have h := lt_of_pow_lt_pow_left₀ 2 (neg_pos.2 hC').le
        (show (-C) ^ 2 < (-C') ^ 2 by rw [neg_sq, neg_sq]; linarith)
      linarith
    have huC : u * C' ≤ u * C := mul_le_mul_of_nonneg_left hCC.le hu.1
    have hdd : d ≤ d' := by
      by_contra h
      have a₁ := mul_lt_mul_of_pos_right (show 1 - d < 1 - d' by linarith) (hq hC)
      have a₂ := mul_le_mul_of_nonneg_left (show 1 - u - u * C ≤ 1 - u - u * C' by linarith)
        (show 0 ≤ 1 - d' by linarith)
      linarith
    have hud : u * d ≤ u * d' := mul_le_mul_of_nonneg_left hdd hu.1
    have h := congrArg (· ^ 2) hb
    simp only [mul_pow] at h
    have a₁ : (1 - u * d') ^ 2 * S' ^ 2 ≤ (1 - u * d) ^ 2 * S' ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hm hd').le (by linarith) 2) (sq_nonneg S')
    have a₂ := mul_lt_mul_of_pos_left hlt (pow_pos (hm hd) 2)
    linarith
  have hSS : S ^ 2 = S' ^ 2 := le_antisymm (not_lt.1 (key hd hd' hC hC' hCS hCS' ha hb))
    (not_lt.1 (key hd' hd hC' hC hCS' hCS ha.symm hb.symm))
  have hCC : C = C' := by
    have h := (pow_left_inj₀ (neg_pos.2 hC).le (neg_pos.2 hC').le two_ne_zero).1
      (show (-C) ^ 2 = (-C') ^ 2 by rw [neg_sq, neg_sq]; linarith)
    linarith
  subst hCC
  have hdd : d = d' := by
    have := mul_right_cancel₀ (hq hC).ne' ha
    linarith
  subst hdd
  exact ⟨rfl, mul_left_cancel₀ (hm hd).ne' hb, rfl⟩

/-- The two coordinates of a point in a page determine the angle and the depth. -/
theorem eq_of_pageX_eq {u d d' C C' S S' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hCS : S ^ 2 + C ^ 2 = 1) (hCS' : S' ^ 2 + C' ^ 2 = 1)
    (hd : d = 0 ∨ |d| ≤ 1 / 10 ∧ C < 0 ∧ |S| < 1 / 4)
    (hd' : d' = 0 ∨ |d'| ≤ 1 / 10 ∧ C' < 0 ∧ |S'| < 1 / 4)
    (ha : pageX u d C = pageX u d' C') (hb : (1 - u * d) * S = (1 - u * d') * S') :
    C = C' ∧ S = S' ∧ d = d' := by
  obtain ⟨p₁, p₂, p₃⟩ := pageX_sign hu hCS hd
  obtain ⟨q₁, q₂, q₃⟩ := pageX_sign hu hCS' hd'
  by_cases h0 : d = 0 ∧ d' = 0
  · obtain ⟨rfl, rfl⟩ := h0
    have hS : S = S' := by linarith
    subst hS
    refine ⟨?_, rfl, rfl⟩
    have hsq : C ^ 2 = C' ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact h
    · rcases lt_trichotomy C 0 with hC | hC | hC
      · linarith [p₃ hC, q₁ (by linarith)]
      · linarith
      · linarith [p₁ hC, q₃ (by linarith)]
  · have hle : |d| ≤ 1 / 10 := by
      rcases hd with rfl | hd
      · norm_num
      · exact hd.1
    have hle' : |d'| ≤ 1 / 10 := by
      rcases hd' with rfl | hd'
      · norm_num
      · exact hd'.1
    have hm : ∀ {d : ℝ}, |d| ≤ 1 / 10 → |u * d| ≤ 1 / 10 := fun {d} hd => by
      rw [abs_mul, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (abs_nonneg d) hu.2).trans hd
    have hS : ∀ {d d' S S' : ℝ}, |d| ≤ 1 / 10 → |d'| ≤ 1 / 10 →
        (1 - u * d) * S = (1 - u * d') * S' → |S| < 1 / 4 → |S'| < 1 / 2 := by
      intro d d' S S' hd hd' hb hS
      obtain ⟨h₁, h₂⟩ := abs_le.1 (hm hd)
      obtain ⟨h₃, h₄⟩ := abs_le.1 (hm hd')
      have h := congrArg abs hb
      rw [abs_mul, abs_mul, abs_of_pos (show 0 < 1 - u * d by linarith),
        abs_of_pos (show 0 < 1 - u * d' by linarith)] at h
      have h₅ := mul_le_mul (show 1 - u * d ≤ 11 / 10 by linarith) hS.le (abs_nonneg S)
        (by norm_num)
      have h₆ := mul_le_mul_of_nonneg_right (show 9 / 10 ≤ 1 - u * d' by linarith) (abs_nonneg S')
      linarith
    have hboth : (C < 0 ∧ C' < 0) ∧ |S| < 1 / 2 ∧ |S'| < 1 / 2 := by
      have hneg : ∀ {C : ℝ} {x : ℝ}, (0 < C → 0 < x) → (C = 0 → x = 0) → x < 0 → C < 0 :=
        fun {C x} h₁ h₂ hx => by
          rcases lt_trichotomy C 0 with h | h | h
          · exact h
          · linarith [h₂ h]
          · linarith [h₁ h]
      rcases not_and_or.1 h0 with h | h
      · obtain ⟨-, h₁, h₂⟩ := hd.resolve_left h
        exact ⟨⟨h₁, hneg q₁ q₂ (ha ▸ p₃ h₁)⟩, h₂.trans (by norm_num), hS hle hle' hb h₂⟩
      · obtain ⟨-, h₁, h₂⟩ := hd'.resolve_left h
        exact ⟨⟨hneg p₁ p₂ (ha ▸ q₃ h₁), h₁⟩, hS hle' hle hb.symm h₂, h₂.trans (by norm_num)⟩
    obtain ⟨⟨hC, hC'⟩, hS₁, hS₂⟩ := hboth
    have hstep : ∀ {C S : ℝ}, S ^ 2 + C ^ 2 = 1 → C < 0 → |S| < 1 / 2 → step C = -1 := by
      intro C S h hC hS
      have h₁ : S ^ 2 < (1 / 2) ^ 2 := sq_lt_sq' (by linarith [(abs_lt.1 hS).1]) (abs_lt.1 hS).2
      have h₂ : 1 / 2 ≤ -C := by
        by_contra h'
        have := pow_lt_pow_left₀ (not_le.1 h') (neg_pos.2 hC).le two_ne_zero
        rw [neg_sq] at this
        linarith
      have h₃ := step_of_le h₂
      rw [step_neg] at h₃
      linarith
    rw [pageX, pageX, hstep hCS hC hS₁, hstep hCS' hC' hS₂] at ha
    exact eq_of_page_eq hu hle hle' hC hC' hCS hCS' (by linarith) hb

variable {n : ℕ} (w : BraidWord n)

/-- The depth of a loop at the angle `θ`, in units of the radius. -/
def pageDepth (p : Fin n) (θ : ℝ) : ℝ := depth w p ((2 * π)⁻¹ * θ) / 5

/-- The loops at the angle `θ` on the way from the box with return paths, in the weight `1 - u`, to
a closed braid, in the weight `u`. -/
def pageCurve (u : ℝ) (p : Fin n) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[slotPos w p ((2 * π)⁻¹ * θ),
    (5 - 4 * u) * pageX u (pageDepth w p θ) (Real.cos θ) + 5 * (1 - u),
    (2 - u) * ((1 - u * pageDepth w p θ) * Real.sin θ) + (1 - u) / 2]

/-- The depth is a smooth function of the angle. -/
theorem contDiff_pageDepth (p : Fin n) : ContDiff ℝ ∞ (pageDepth w p) :=
  ((contDiff_depth w p).comp (by fun_prop)).div_const 5

/-- The curves are smooth in the weight and the angle. -/
theorem contDiff_pageCurve (p : Fin n) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => pageCurve w x.1 p x.2 := by
  have hX : ContDiff ℝ ∞ fun x : ℝ × ℝ => slotPos w p ((2 * π)⁻¹ * x.2) :=
    (contDiff_slotPos w p).comp (by fun_prop)
  have hd : ContDiff ℝ ∞ fun x : ℝ × ℝ => pageDepth w p x.2 :=
    (contDiff_pageDepth w p).comp contDiff_snd
  have hc : ContDiff ℝ ∞ fun x : ℝ × ℝ => Real.cos x.2 := by fun_prop
  have hs : ContDiff ℝ ∞ fun x : ℝ × ℝ => Real.sin x.2 := by fun_prop
  have hu : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.1 := contDiff_fst
  have hP : ContDiff ℝ ∞ fun x : ℝ × ℝ => pageX x.1 (pageDepth w p x.2) (Real.cos x.2) :=
    ((contDiff_const.sub hu).mul ((contDiff_step.comp hc).add hd)).add
      (hu.mul ((contDiff_const.sub hd).mul hc))
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · exact hX
  · exact ((contDiff_const.sub (contDiff_const.mul hu)).mul hP).add
      (contDiff_const.mul (contDiff_const.sub hu))
  · exact ((contDiff_const.sub hu).mul ((contDiff_const.sub (hu.mul hd)).mul hs)).add
      ((contDiff_const.sub hu).div_const 2)

/-- The curves close up after a full turn. -/
theorem pageCurve_periodic (u : ℝ) (p : Fin n) : Periodic (pageCurve w u p) (2 * π) := fun θ => by
  have e : (2 * π)⁻¹ * (θ + 2 * π) = (2 * π)⁻¹ * θ + 1 := by
    rw [mul_add, inv_mul_cancel₀ (by positivity)]
  simp only [pageCurve, pageDepth, e, depth_add_one, slotPos_add_one, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

/-- The depth is small, and zero unless the loop is among the strands. -/
theorem pageDepth_cases {w : BraidWord n} (hw : toPerm (ofWord w) = 1) (p : Fin n) (θ : ℝ) :
    pageDepth w p θ = 0 ∨
      |pageDepth w p θ| ≤ 1 / 10 ∧ Real.cos θ < 0 ∧ |Real.sin θ| < 1 / 4 := by
  have e : 2 * π * ((2 * π)⁻¹ * θ) = θ := mul_inv_cancel_left₀ (by positivity) θ
  by_cases h : 1 / 4 ≤ |Real.sin θ| ∨ 0 ≤ Real.cos θ
  · left
    rw [pageDepth, (eq_base_of_rest hw p (t := (2 * π)⁻¹ * θ) (by rwa [e])).2, zero_div]
  · obtain ⟨h₁, h₂⟩ := not_or.1 h
    refine Or.inr ⟨?_, not_le.1 h₂, not_le.1 h₁⟩
    rw [pageDepth, abs_div, abs_of_pos (show (0 : ℝ) < 5 by norm_num)]
    linarith [abs_depth_le w p ((2 * π)⁻¹ * θ)]

/-- **No common points.** The curves of a stage meet neither each other nor themselves. -/
theorem pageCurve_eq {w : BraidWord n} (hw : toPerm (ofWord w) = 1) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) {p q : Fin n} {s t : ℝ}
    (h : pageCurve w u p s = pageCurve w u q t) : p = q ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  have hx := fun j => congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x j) h
  have h0 : slotPos w p ((2 * π)⁻¹ * s) = slotPos w q ((2 * π)⁻¹ * t) := hx 0
  have h1 : (5 - 4 * u) * pageX u (pageDepth w p s) (Real.cos s) + 5 * (1 - u) =
      (5 - 4 * u) * pageX u (pageDepth w q t) (Real.cos t) + 5 * (1 - u) := hx 1
  have h2 : (2 - u) * ((1 - u * pageDepth w p s) * Real.sin s) + (1 - u) / 2 =
      (2 - u) * ((1 - u * pageDepth w q t) * Real.sin t) + (1 - u) / 2 := hx 2
  obtain ⟨hc, hs, hd⟩ := eq_of_pageX_eq hu (Real.sin_sq_add_cos_sq s) (Real.sin_sq_add_cos_sq t)
    (pageDepth_cases hw p s) (pageDepth_cases hw q t)
    (mul_left_cancel₀ (show 5 - 4 * u ≠ 0 by linarith [hu.2]) (add_right_cancel h1))
    (mul_left_cancel₀ (show 2 - u ≠ 0 by linarith [hu.2]) (add_right_cancel h2))
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  have hst : (2 * π)⁻¹ * s = (2 * π)⁻¹ * t + k := by
    have e : s = t + 2 * π * k := by linarith
    rw [e, mul_add, inv_mul_cancel_left₀ (by positivity)]
  refine ⟨?_, k, by rw [hk, mul_comm]⟩
  have hX : slotPos w p ((2 * π)⁻¹ * s) = slotPos w p ((2 * π)⁻¹ * t) := by
    rw [hst]
    simpa using (show Periodic (slotPos w p) 1 from slotPos_add_one w p).int_mul k _
  have hD : depth w p ((2 * π)⁻¹ * s) = depth w p ((2 * π)⁻¹ * t) := by
    rw [hst]
    simpa using (show Periodic (depth w p) 1 from depth_add_one w p).int_mul k _
  refine injective_slotPos_depth hw ((2 * π)⁻¹ * t) (Prod.ext (hX.symm.trans h0) (hD.symm.trans ?_))
  unfold pageDepth at hd
  linarith

/-- The two coordinates in a page are never stationary together. -/
theorem not_stationary {u θ : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {d : ℝ → ℝ}
    (hd : DifferentiableAt ℝ d θ)
    (hcases : ∀ s, d s = 0 ∨ |d s| ≤ 1 / 10 ∧ Real.cos s < 0 ∧ |Real.sin s| < 1 / 4)
    (ha : HasDerivAt (fun s => pageX u (d s) (Real.cos s)) 0 θ)
    (hb : HasDerivAt (fun s => (1 - u * d s) * Real.sin s) 0 θ) : False := by
  have hsq := Real.sin_sq_add_cos_sq θ
  have hcont : ContinuousAt Real.cos θ := Real.continuous_cos.continuousAt
  rcases lt_or_ge (-(3 / 5)) (Real.cos θ) with hc | hc
  · have hrest : ∀ᶠ s in nhds θ, d s = 0 := by
      filter_upwards [hcont.eventually (lt_mem_nhds hc)] with s hs
      refine (hcases s).resolve_right fun h' => ?_
      have := Real.sin_sq_add_cos_sq s
      have h₁ := abs_lt.1 h'.2.2
      nlinarith [h'.2.1]
    have hb' : HasDerivAt Real.sin 0 θ := hb.congr_of_eventuallyEq (by
      filter_upwards [hrest] with s hs
      rw [hs, mul_zero, sub_zero, one_mul])
    have hcos : Real.cos θ = 0 := (Real.hasDerivAt_sin θ).unique hb'
    have ha' : HasDerivAt (fun s => (1 - u) * step (Real.cos s) + u * Real.cos s) 0 θ :=
      ha.congr_of_eventuallyEq (by
        filter_upwards [hrest] with s hs
        rw [hs, pageX]
        ring)
    have hstep : HasDerivAt (fun s => step (Real.cos s)) (1 * -Real.sin θ) θ := by
      have h := StrandLoop.hasDerivAt_step_zero
      rw [← hcos] at h
      exact h.comp θ (Real.hasDerivAt_cos θ)
    have h₁ := ((hstep.const_mul (1 - u)).add ((Real.hasDerivAt_cos θ).const_mul u)).unique ha'
    have hsin : Real.sin θ = 0 := by linarith
    rw [hcos, hsin] at hsq
    norm_num at hsq
  · have hd' := hd.hasDerivAt
    have hnear : ∀ᶠ s in nhds θ, step (Real.cos s) = -1 := by
      filter_upwards [hcont.eventually (gt_mem_nhds (show Real.cos θ < -(1 / 2) by linarith))]
        with s hs
      have h := step_of_le (show 1 / 2 ≤ -Real.cos s by linarith)
      rw [step_neg] at h
      linarith
    have ha' : HasDerivAt (fun s => (1 - u) * (-1 + d s) + u * ((1 - d s) * Real.cos s)) 0 θ :=
      ha.congr_of_eventuallyEq (by
        filter_upwards [hnear] with s hs
        rw [pageX, hs])
    have e₁ := (((hd'.const_add (-1)).const_mul (1 - u)).add
      (((hd'.const_sub 1).mul (Real.hasDerivAt_cos θ)).const_mul u)).unique ha'
    have e₂ := (((hd'.const_mul u).const_sub 1).mul (Real.hasDerivAt_sin θ)).unique hb
    have hle : |d θ| ≤ 1 / 10 := by
      rcases hcases θ with h | h
      · rw [h]; norm_num
      · exact h.1
    obtain ⟨h₁, h₂⟩ := abs_le.1 hle
    have hq : 0 < 1 - u - u * Real.cos θ := by nlinarith [hu.1, hu.2]
    have hm : 0 < 1 - u * d θ := by nlinarith [hu.1, hu.2]
    have e₃ : (1 - u * d θ) * (1 - u - u * Real.cos θ) * Real.cos θ =
        u ^ 2 * (1 - d θ) * Real.sin θ ^ 2 := by
      linear_combination (1 - u - u * Real.cos θ) * e₂ + u * Real.sin θ * e₁
    have h₃ : 0 ≤ u ^ 2 * (1 - d θ) * Real.sin θ ^ 2 :=
      mul_nonneg (mul_nonneg (sq_nonneg u) (by linarith)) (sq_nonneg _)
    have h₄ := mul_neg_of_pos_of_neg (mul_pos hm hq) (show Real.cos θ < 0 by linarith)
    linarith

/-- **No stationary points.** The curves of a stage are regular. -/
theorem deriv_pageCurve_ne_zero {w : BraidWord n} (hw : toPerm (ofWord w) = 1) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (p : Fin n) (θ : ℝ) : deriv (pageCurve w u p) θ ≠ 0 := by
  intro h
  have hsmooth : ContDiff ℝ ∞ (pageCurve w u p) :=
    ContDiff.comp (g := fun x : ℝ × ℝ => pageCurve w x.1 p x.2) (f := fun s : ℝ => (u, s))
      (contDiff_pageCurve w p) (by fun_prop)
  have hd : HasDerivAt (pageCurve w u p) (deriv (pageCurve w u p) θ) θ :=
    (hsmooth.differentiable (by simp) θ).hasDerivAt
  rw [h] at hd
  have hj : ∀ j, HasDerivAt (fun s => pageCurve w u p s j) 0 θ := fun j => by
    have h' := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt θ hd
    rwa [map_zero] at h'
  have h₁ : HasDerivAt (fun s => (5 - 4 * u) * pageX u (pageDepth w p s) (Real.cos s) +
    5 * (1 - u)) 0 θ := hj 1
  have h₂ : HasDerivAt (fun s => (2 - u) * ((1 - u * pageDepth w p s) * Real.sin s) +
    (1 - u) / 2) 0 θ := hj 2
  have k₁ : 5 - 4 * u ≠ 0 := by linarith [hu.2]
  have k₂ : 2 - u ≠ 0 := by linarith [hu.2]
  refine not_stationary hu ((contDiff_pageDepth w p).differentiable (by simp) θ)
    (pageDepth_cases hw p) ?_ ?_
  · have h₃ := (h₁.sub_const (5 * (1 - u))).const_mul (5 - 4 * u)⁻¹
    simpa only [add_sub_cancel_right, inv_mul_cancel_left₀ k₁, mul_zero] using h₃
  · have h₃ := (h₂.sub_const ((1 - u) / 2)).const_mul (2 - u)⁻¹
    simpa only [add_sub_cancel_right, inv_mul_cancel_left₀ k₂, mul_zero] using h₃

end Published2.Links.PureBraidClosure

end
