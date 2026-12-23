/-
The model crosscap near the hole as a twisted rectangle.
-/
import Canon.Lemmas.GordonLitherland.CrosscapCore
import Canon.Lemmas.GordonLitherland.Increments
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The twisted rectangle of the model crosscap

The part of the model surface below the broken line `y₁ + |y₂| = 4` is the image of a rectangle
whose two vertical sides are glued with a half turn, a Möbius band.  A circle-valued function on
it has a lift on the rectangle, which jumps between the two sides by the increase round the core.
So along the kink it increases by its increase along the broken line less twice that round the
core.

## Main definitions

* `Knot.GordonLitherland.Crosscap.sheetPt`, `Knot.GordonLitherland.Crosscap.nearPart`,
  `Knot.GordonLitherland.Crosscap.farPart`.

## Main results

* `Knot.GordonLitherland.Crosscap.image_sheetPt`.
* `Knot.GordonLitherland.Crosscap.exists_continuousOn_lift_nearPart`.
* `Knot.GordonLitherland.Crosscap.liftIncrease_kink`.
-/

open Set Real AddCircle
open scoped ContDiff Topology

noncomputable section

namespace Knot.GordonLitherland.Crosscap

/-- The reciprocal of the distance of the broken line and the edge line from the axis. -/
def tentInv (θ : ℝ) : ℝ := max ((cos θ + |sin θ|) / 4) (-cos θ / 2)

/-- The distance from the axis of the first of the broken line and the edge line. -/
def tentRadius (θ : ℝ) : ℝ := (tentInv θ)⁻¹

/-- The distance from the axis in the rectangle. -/
def sheetRadius (θ a : ℝ) : ℝ :=
  (3 / 2 + (a - 1 / 2) * cos (twist θ)) * holeRadius θ +
    a * (tentRadius θ - 2 * holeRadius θ)

/-- The parametrisation of the surface near the hole by the rectangle. -/
def sheetPt (θ a : ℝ) : E3 :=
  vec ((a - 1 / 2) * sin (twist θ)) (sheetRadius θ a * cos θ) (sheetRadius θ a * sin θ)

/-- The rectangle. -/
def sheetBox : Set (ℝ × ℝ) := Icc (-π) π ×ˢ Icc 0 1

/-- The model surface below the broken line. -/
def nearPart : Set E3 := {p | p ∈ surface ∧ p 1 + |p 2| ≤ 4}

/-- The half-plane above the broken line. -/
def farPart : Set E3 := {p | p 0 = 0 ∧ -2 ≤ p 1 ∧ 4 ≤ p 1 + |p 2|}

/-- The broken line. -/
def tentPt (t : ℝ) : E3 := vec 0 (4 - |t|) t

/-- The broken line and the edge line are away from the axis in each direction. -/
theorem tentInv_pos (θ : ℝ) : 0 < tentInv θ := by
  rcases lt_or_ge (cos θ) 0 with h | h
  · exact lt_max_of_lt_right (by linarith)
  · refine lt_max_of_lt_left ?_
    have := sin_sq_add_cos_sq θ
    rw [← sq_abs (sin θ)] at this
    nlinarith [abs_nonneg (sin θ)]

/-- The broken line and the edge line have distance at least two from the axis. -/
theorem two_le_tentRadius (θ : ℝ) : 2 ≤ tentRadius θ := by
  have h : tentInv θ ≤ 1 / 2 := max_le (by linarith [abs_sin_le_one θ, cos_le_one θ])
    (by linarith [neg_one_le_cos θ])
  rw [tentRadius, le_inv_comm₀ two_pos (tentInv_pos θ)]
  linarith

/-- The boundary of the rectangle's image in each direction is continuous. -/
theorem continuous_tentRadius : Continuous tentRadius :=
  Continuous.inv₀ (by unfold tentInv; fun_prop) fun θ => (tentInv_pos θ).ne'

/-- The parametrisation is continuous. -/
theorem continuous_sheetPt : Continuous fun q : ℝ × ℝ => sheetPt q.1 q.2 := by
  have h1 := continuous_tentRadius.comp (continuous_fst (X := ℝ) (Y := ℝ))
  have h2 := contDiff_holeRadius.continuous.comp (continuous_fst (X := ℝ) (Y := ℝ))
  have h3 := contDiff_twist.continuous.comp (continuous_fst (X := ℝ) (Y := ℝ))
  have hr : Continuous fun q : ℝ × ℝ => sheetRadius q.1 q.2 :=
    ((continuous_const.add ((continuous_snd.sub continuous_const).mul
      (continuous_cos.comp h3))).mul h2).add
      (continuous_snd.mul (h1.sub (continuous_const.mul h2)))
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i
    · exact (continuous_snd.sub continuous_const).mul (continuous_sin.comp h3)
    · exact hr.mul (continuous_cos.comp continuous_fst)
    · exact hr.mul (continuous_sin.comp continuous_fst))

/-- The twist is a quarter turn half way. -/
theorem twist_pi : twist π = π / 2 := by
  have hh : smoothTransition (1 / 2 : ℝ) = 1 / 2 := by
    have h1 : expNegInvGlue (1 / 2 : ℝ) ≠ 0 := (expNegInvGlue.pos_of_pos (by norm_num)).ne'
    rw [smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    field_simp
    norm_num
  rw [twist_of_mem (k := 0) (by constructor <;> simp [pi_pos.le, pi_pos])]
  push_cast
  rw [zero_add, zero_mul, sub_zero, sub_self, mul_zero, zero_add, hh]
  ring

/-- The twist is a quarter turn the other way at the other side. -/
theorem twist_neg_pi : twist (-π) = -(π / 2) := by
  have h := twist_add_two_pi (-π)
  rw [show -π + 2 * π = π by ring, twist_pi] at h
  linarith

/-- In the rectangle the band does not turn over. -/
theorem cos_twist_nonneg {θ : ℝ} (h : θ ∈ Icc (-π) π) : 0 ≤ cos (twist θ) := by
  have hp := pi_pos
  have hmid : π * smoothTransition (8 * (π - π) + 1 / 2) = π / 2 := by
    have := twist_pi
    rw [twist_of_mem (k := 0) (by constructor <;> simp [hp.le, hp])] at this
    simpa using this
  refine cos_nonneg_of_mem_Icc ?_
  rcases le_or_gt 0 θ with h0 | h0
  · have e := twist_of_mem (θ := θ) (k := 0)
      (by constructor <;> norm_num <;> linarith [h.2])
    have h1 := smoothTransition.monotone
      (show 8 * (θ - π) + 1 / 2 ≤ 8 * (π - π) + 1 / 2 by linarith [h.2])
    have h2 := smoothTransition.nonneg (8 * (θ - π) + 1 / 2)
    push_cast at e
    rw [zero_add, zero_mul, sub_zero] at e
    rw [e]
    constructor <;> nlinarith
  · have e := twist_of_mem (θ := θ) (k := -1)
      (by constructor <;> norm_num <;> linarith [h.1])
    have h1 := smoothTransition.monotone
      (show 8 * (π - π) + 1 / 2 ≤ 8 * (θ + 2 * π - π) + 1 / 2 by linarith [h.1])
    have h2 := smoothTransition.le_one (8 * (θ + 2 * π - π) + 1 / 2)
    push_cast at e
    rw [neg_one_mul, sub_neg_eq_add] at e
    rw [e]
    constructor <;> nlinarith

/-- In a direction of the edge line next to the neck the rectangle reaches the edge line. -/
theorem tentRadius_line {q : ℝ} (hq : |q| ≤ 3) (k : ℤ) :
    tentRadius (π - arctan q + k * (2 * π)) = 2 * √(1 + q ^ 2) := by
  have hs : 0 < √(1 + q ^ 2) := sqrt_pos.2 (by positivity)
  rw [tentRadius, tentInv, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, cos_pi_sub_arctan,
    sin_pi_sub_arctan, abs_div, abs_of_pos hs, max_eq_right, inv_eq_iff_eq_inv, mul_inv]
  · field_simp
  · rw [show (-(1 / √(1 + q ^ 2)) + |q| / √(1 + q ^ 2)) / 4 = (|q| - 1) / √(1 + q ^ 2) / 4 by
        ring, show - -(1 / √(1 + q ^ 2)) / 2 = 2 / √(1 + q ^ 2) / 4 by ring]
    gcongr
    linarith

/-- In a direction of the neck the hole has a straight edge. -/
theorem holeRadius_line {q : ℝ} (hq : |q| ≤ 1 / 4) (k : ℤ) :
    holeRadius (π - arctan q + k * (2 * π)) = √(1 + q ^ 2) := by
  rw [holeRadius, cos_add_int_mul_two_pi, cos_pi_sub_arctan,
    holeProfile_of_le (by linarith [one_div_sqrt_ge hq]), inv_neg, neg_neg, one_div, inv_inv]

/-- Each direction is one of the neck, where the rectangle is the band, or one in which the
surface is flat. -/
theorem neck_or_flat {θ : ℝ} (h : θ ∈ Icc (-π) π) :
    tentRadius θ = 2 * holeRadius θ ∨
      (sin (twist θ) = 0 ∧ cos (twist θ) = 1 ∧ -cos θ ≤ 8 * |sin θ|) := by
  rcases exists_neck_or_flat θ with ⟨q, k, hq, rfl⟩ | ⟨hs, hc⟩
  · exact Or.inl (by rw [tentRadius_line (by linarith), holeRadius_line (by linarith)])
  · refine Or.inr ⟨hs, ?_, hc⟩
    nlinarith [sin_sq_add_cos_sq (twist θ), cos_twist_nonneg h]

/-- Where the rectangle is the band it is parametrised like it. -/
theorem sheetPt_eq_bandPt {θ : ℝ} (h : tentRadius θ = 2 * holeRadius θ) (a : ℝ) :
    sheetPt θ a = bandPt θ (a - 1 / 2) := by
  simp only [sheetPt, sheetRadius, bandPt, planeRadius, h, sub_self, mul_zero, add_zero]

/-- The bottom of the rectangle runs round the hole. -/
theorem sheetPt_zero (θ : ℝ) : sheetPt θ 0 = bandPt θ (-1 / 2) := by
  simp only [sheetPt, sheetRadius, bandPt, planeRadius]
  congr 1 <;> ring

/-- Bounds on the distance from the axis in the rectangle. -/
theorem sheetRadius_bounds {θ a : ℝ} (hθ : θ ∈ Icc (-π) π) (ha : a ∈ Icc (0 : ℝ) 1) :
    1 ≤ sheetRadius θ a ∧ sheetRadius θ a ≤ tentRadius θ := by
  obtain ⟨R1, R2, -⟩ := holeRadius_bounds θ
  have hc0 := cos_twist_nonneg hθ
  have hc1 := cos_le_one (twist θ)
  have hT := two_le_tentRadius θ
  have he : sheetRadius θ a = (1 - a) * ((3 / 2 - cos (twist θ) / 2) * holeRadius θ) +
      a * (tentRadius θ - (1 - cos (twist θ)) / 2 * holeRadius θ) := by
    rw [sheetRadius]; ring
  have l0 : 1 ≤ (3 / 2 - cos (twist θ) / 2) * holeRadius θ ∧
      (3 / 2 - cos (twist θ) / 2) * holeRadius θ ≤ tentRadius θ :=
    ⟨by nlinarith, by nlinarith⟩
  have l1 : 1 ≤ tentRadius θ - (1 - cos (twist θ)) / 2 * holeRadius θ ∧
      tentRadius θ - (1 - cos (twist θ)) / 2 * holeRadius θ ≤ tentRadius θ :=
    ⟨by nlinarith, by nlinarith⟩
  obtain ⟨a0, a1⟩ := ha
  rw [he]
  constructor <;> nlinarith [l0.1, l0.2, l1.1, l1.2]

/-- The rectangle is mapped below the broken line. -/
theorem sheetPt_mem {θ a : ℝ} (hθ : θ ∈ Icc (-π) π) (ha : a ∈ Icc (0 : ℝ) 1) :
    sheetPt θ a ∈ nearPart := by
  obtain ⟨hr, hr'⟩ := sheetRadius_bounds hθ ha
  have hr0 : 0 < sheetRadius θ a := lt_of_lt_of_le one_pos hr
  have hle : sheetRadius θ a * tentInv θ ≤ 1 := by
    calc sheetRadius θ a * tentInv θ ≤ tentRadius θ * tentInv θ :=
          mul_le_mul_of_nonneg_right hr' (tentInv_pos θ).le
      _ = 1 := inv_mul_cancel₀ (tentInv_pos θ).ne'
  have h1 : sheetRadius θ a * ((cos θ + |sin θ|) / 4) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hr0.le).trans hle
  refine ⟨?_, ?_⟩
  · rcases neck_or_flat hθ with h | ⟨hs, hc, hcone⟩
    · rw [sheetPt_eq_bandPt h]
      exact bandPt_mem_surface θ (abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩)
    · have h2 : sheetRadius θ a * (-cos θ / 2) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hr0.le).trans hle
      have hrad : radius (sheetPt θ a) = sheetRadius θ a := by
        rw [radius, sheetPt, vec_one, vec_two, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq,
          mul_one, sqrt_sq hr0.le]
      refine Or.inl ⟨by simp [sheetPt, hs], ?_, ?_, ?_⟩
      · simp only [sheetPt, vec_one]; linarith
      · rw [hole, hrad, sheetPt, vec_one, mul_div_cancel_left₀ _ hr0.ne']
        show 0 ≤ sheetRadius θ a - holeRadius θ
        rw [sheetRadius, hc]
        obtain ⟨R1, R2, -⟩ := holeRadius_bounds θ
        nlinarith [ha.1, ha.2, two_le_tentRadius θ]
      · simp only [sheetPt, vec_one, vec_two, abs_mul, abs_of_pos hr0]
        nlinarith
  · simp only [sheetPt, vec_one, vec_two, abs_mul, abs_of_pos hr0]
    linarith

/-- The two vertical sides are glued with a half turn. -/
theorem sheetPt_pi (a : ℝ) : sheetPt π (1 - a) = sheetPt (-π) a := by
  have hR : holeRadius (-π) = holeRadius π := by rw [holeRadius, holeRadius, cos_neg]
  have hT : tentRadius (-π) = tentRadius π := by simp [tentRadius, tentInv]
  have h2 : tentRadius π = 2 * holeRadius π := by
    have e1 := tentRadius_line (q := 0) (by norm_num) 0
    have e2 := holeRadius_line (q := 0) (by norm_num) 0
    simp only [arctan_zero, sub_zero, Int.cast_zero, zero_mul, add_zero] at e1 e2
    rw [e1, e2]
  simp only [sheetPt, sheetRadius, twist_pi, twist_neg_pi, hR, hT, h2, cos_neg, sin_neg,
    cos_pi_div_two, sin_pi_div_two, sin_pi, mul_zero, sub_self, add_zero, neg_zero]
  congr 1
  ring

/-- The rectangle meets itself only on the glued sides. -/
theorem eq_or_of_sheetPt_eq {θ θ' a a' : ℝ} (hθ : θ ∈ Icc (-π) π) (hθ' : θ' ∈ Icc (-π) π)
    (ha : a ∈ Icc (0 : ℝ) 1) (ha' : a' ∈ Icc (0 : ℝ) 1) (h : sheetPt θ a = sheetPt θ' a') :
    (θ = θ' ∧ a = a') ∨ (θ = π ∧ θ' = -π ∧ a = 1 - a') ∨ (θ = -π ∧ θ' = π ∧ a = 1 - a') := by
  obtain ⟨e0, e1, e2⟩ := eq_vec_iff.1 h
  simp only [sheetPt, vec_zero, vec_one, vec_two] at e0 e1 e2
  have hr := (sheetRadius_bounds hθ ha).1
  have hr' := (sheetRadius_bounds hθ' ha').1
  have hreq : sheetRadius θ a = sheetRadius θ' a' := by
    refine (sq_eq_sq₀ (by linarith) (by linarith)).1 ?_
    linear_combination (sheetRadius θ a * cos θ + sheetRadius θ' a' * cos θ') * e1 +
      (sheetRadius θ a * sin θ + sheetRadius θ' a' * sin θ') * e2 -
      sheetRadius θ a ^ 2 * sin_sq_add_cos_sq θ + sheetRadius θ' a' ^ 2 * sin_sq_add_cos_sq θ'
  rw [← hreq] at e1 e2
  have hne : sheetRadius θ a ≠ 0 := by linarith
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj
    (mul_left_cancel₀ hne e1) (mul_left_cancel₀ hne e2))
  have hk1 : -1 ≤ k ∧ k ≤ 1 := by
    constructor
    · exact_mod_cast (show ((-1 : ℤ) : ℝ) ≤ k by
        push_cast; nlinarith [pi_pos, hθ.1, hθ'.2])
    · exact_mod_cast (show (k : ℝ) ≤ ((1 : ℤ) : ℝ) by
        push_cast; nlinarith [pi_pos, hθ.2, hθ'.1])
  obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  · push_cast at hk
    obtain ⟨rfl, rfl⟩ : θ = -π ∧ θ' = π := ⟨by linarith [hθ.1, hθ'.2], by linarith [hθ.1, hθ'.2]⟩
    rw [twist_pi, twist_neg_pi, sin_neg, sin_pi_div_two] at e0
    exact Or.inr (Or.inr ⟨rfl, rfl, by linarith⟩)
  · obtain rfl : θ = θ' := by push_cast at hk; linarith
    refine Or.inl ⟨rfl, ?_⟩
    rcases eq_or_ne (sin (twist θ)) 0 with hs | hs
    · have hc : cos (twist θ) = 1 := by
        nlinarith [sin_sq_add_cos_sq (twist θ), cos_twist_nonneg hθ]
      simp only [sheetRadius, hc] at hreq
      have h2 := two_le_tentRadius θ
      have h3 := (holeRadius_bounds θ).2.1
      exact mul_right_cancel₀ (show tentRadius θ - holeRadius θ ≠ 0 by linarith)
        (by linear_combination hreq)
    · linarith [mul_right_cancel₀ hs e0]
  · push_cast at hk
    obtain ⟨rfl, rfl⟩ : θ = π ∧ θ' = -π := ⟨by linarith [hθ.2, hθ'.1], by linarith [hθ.2, hθ'.1]⟩
    rw [twist_pi, twist_neg_pi, sin_neg, sin_pi_div_two] at e0
    exact Or.inr (Or.inl ⟨rfl, rfl, by linarith⟩)

/-- **The surface below the broken line is the image of the rectangle.** -/
theorem image_sheetPt : (fun q : ℝ × ℝ => sheetPt q.1 q.2) '' sheetBox = nearPart := by
  refine Subset.antisymm (image_subset_iff.2 fun q hq => sheetPt_mem hq.1 hq.2) fun p hp => ?_
  rcases hp.1 with ⟨h0, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have hr := one_le_radius h2
    obtain ⟨θ, ⟨hθ1, hθ2⟩, e1, e2⟩ := exists_angle p
    rw [e1, e2, abs_mul, abs_of_pos (lt_of_lt_of_le one_pos hr)] at h3
    have hz := twist_eq_zero (abs_le_of_cone
      ((abs_le.2 ⟨hθ1.le, hθ2⟩).trans (by linarith)) (show -cos θ ≤ 8 * |sin θ| by nlinarith))
    have hR : holeRadius θ ≤ radius p := by
      rw [hole, e1, mul_div_cancel_left₀ _ (by linarith : radius p ≠ 0)] at h2
      rw [holeRadius]
      linarith
    have hT : radius p ≤ tentRadius θ := by
      have hle : radius p * tentInv θ ≤ 1 := by
        rw [tentInv, mul_max_of_nonneg _ _ (by linarith)]
        have h4 := hp.2
        rw [e1] at h1
        rw [e1, e2, abs_mul, abs_of_pos (lt_of_lt_of_le one_pos hr)] at h4
        exact max_le (by linarith) (by linarith)
      rw [tentRadius, ← one_div, le_div_iff₀ (tentInv_pos θ)]
      exact hle
    have hd : 0 < tentRadius θ - holeRadius θ := by
      linarith [two_le_tentRadius θ, (holeRadius_bounds θ).2.1]
    refine ⟨(θ, (radius p - holeRadius θ) / (tentRadius θ - holeRadius θ)),
      ⟨⟨hθ1.le, hθ2⟩, div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩, ?_⟩
    have hrr : sheetRadius θ ((radius p - holeRadius θ) / (tentRadius θ - holeRadius θ)) =
        radius p := by
      rw [sheetRadius, hz, cos_zero]
      field_simp
      ring
    show sheetPt θ _ = p
    rw [eq_comm, sheetPt, hrr, hz, sin_zero, mul_zero, eq_vec_iff]
    exact ⟨h0, e1, e2⟩
  · rw [neckWidth] at h3
    set q := p 2 / -p 1 with hq
    set φ := neckTwist q with hφ
    have hl : 1 ≤ -p 1 := by nlinarith
    have hq8 : |q| ≤ 1 / 8 := by
      rw [hq, abs_div, abs_of_pos (by linarith : (0 : ℝ) < -p 1), div_le_iff₀ (by linarith)]
      linarith
    set a := (-p 1 - 3 / 2) * cos φ + p 0 * sin φ with ha
    have hlev : (-p 1 - 3 / 2) * sin φ - p 0 * cos φ = 0 := h2
    have hpb : p = bandPt (π - arctan q) a := by
      rw [bandPt_neck (by linarith), ← hφ, eq_vec_iff]
      have hX : -p 1 - 3 / 2 = a * cos φ := by
        rw [ha]; linear_combination sin φ * hlev - (-p 1 - 3 / 2) * sin_sq_add_cos_sq φ
      refine ⟨by rw [ha]; linear_combination (-cos φ) * hlev - p 0 * sin_sq_add_cos_sq φ,
        by linarith, ?_⟩
      rw [show 3 / 2 + a * cos φ = -p 1 by linarith, hq, mul_div_cancel₀]
      linarith
    have ha2 : |a| ≤ 1 / 2 := abs_le_of_sq_le_sq (by
      have : a ^ 2 = (-p 1 - 3 / 2) ^ 2 + p 0 ^ 2 := by
        rw [ha]
        linear_combination ((-p 1 - 3 / 2) ^ 2 + p 0 ^ 2) * sin_sq_add_cos_sq φ -
          ((-p 1 - 3 / 2) * sin φ - p 0 * cos φ) * hlev
      rw [this]; linarith) (by norm_num)
    obtain ⟨a1, a2⟩ := abs_le.1 ha2
    have hb1 := (arctan_mem_Ioo q).1
    have hb2 := (arctan_mem_Ioo q).2
    rcases le_or_gt 0 (arctan q) with hs | hs
    · refine ⟨(π - arctan q, a + 1 / 2), ⟨⟨by linarith [pi_pos], by linarith⟩, by linarith,
        by linarith⟩, ?_⟩
      have h4 := tentRadius_line (q := q) (by linarith) 0
      have h5 := holeRadius_line (q := q) (by linarith) 0
      simp only [Int.cast_zero, zero_mul, add_zero] at h4 h5
      show sheetPt _ _ = p
      rw [sheetPt_eq_bandPt (by rw [h4, h5]), hpb]
      simp
    · refine ⟨(π - arctan q + ((-1 : ℤ) : ℝ) * (2 * π), -a + 1 / 2), ⟨⟨?_, ?_⟩, by linarith,
        by linarith⟩, ?_⟩
      · push_cast; linarith
      · push_cast; linarith
      have h4 := tentRadius_line (q := q) (by linarith) (-1)
      have h5 := holeRadius_line (q := q) (by linarith) (-1)
      show sheetPt _ _ = p
      rw [sheetPt_eq_bandPt (by rw [h4, h5]), bandPt_add_int_mul, hpb]
      norm_num

/-- The surface below the broken line is compact. -/
theorem isCompact_nearPart : IsCompact nearPart :=
  image_sheetPt ▸ (isCompact_Icc.prod isCompact_Icc).image continuous_sheetPt

/-- The surface below the broken line is connected. -/
theorem isConnected_nearPart : IsConnected nearPart :=
  image_sheetPt ▸ ((isConnected_Icc (by linarith [pi_pos])).prod
    (isConnected_Icc zero_le_one)).image _ continuous_sheetPt.continuousOn

/-- The half-plane above the broken line lies in the surface. -/
theorem farPart_subset_surface : farPart ⊆ surface := fun p ⟨h0, h1, h2⟩ => by
  refine Or.inl ⟨h0, h1, ?_, ?_⟩
  · by_contra h
    push Not at h
    have hr : radius p ≤ 5 / 4 := not_lt.1 fun h' => (hole_pos_of_lt h').not_ge h.le
    have h2' : |p 2| ≤ radius p := by
      rw [radius, ← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (by nlinarith)
    linarith [(abs_le.1 (abs_le_radius p)).2]
  · by_contra h
    push Not at h
    linarith [abs_nonneg (p 2)]

/-- The surface consists of its part below the broken line and the half-plane above it. -/
theorem surface_eq_union : surface = nearPart ∪ farPart := by
  refine Subset.antisymm (fun p hp => ?_) (union_subset (fun p hp => hp.1) farPart_subset_surface)
  rcases le_or_gt (p 1 + |p 2|) 4 with h | h
  · exact Or.inl ⟨hp, h⟩
  · rcases hp with ⟨h0, h1, -, -⟩ | hb
    · exact Or.inr ⟨h0, h1, h.le⟩
    · obtain ⟨⟨-, h1⟩, h2⟩ := hb.bounds
      linarith

/-- The two parts meet on the broken line. -/
theorem exists_eq_tentPt {p : E3} (h : p ∈ nearPart) (h' : p ∈ farPart) :
    ∃ t ∈ Icc (-6 : ℝ) 6, p = tentPt t := by
  have he : p 1 = 4 - |p 2| := by linarith [h.2, h'.2.2]
  refine ⟨p 2, abs_le.1 (by linarith [h'.2.1]), eq_vec_iff.2 ⟨h'.1, he, rfl⟩⟩

/-- The broken line lies in both parts. -/
theorem tentPt_mem {t : ℝ} (ht : |t| ≤ 6) : tentPt t ∈ nearPart ∧ tentPt t ∈ farPart := by
  have h : tentPt t ∈ farPart := by
    refine ⟨rfl, ?_, ?_⟩ <;> simp only [tentPt, vec_one, vec_two] <;> linarith
  exact ⟨⟨farPart_subset_surface h, by simp [tentPt]⟩, h⟩

/-- The level of the core in the rectangle. -/
def coreLevel (θ : ℝ) : ℝ := holeRadius θ / 2 / (tentRadius θ - holeRadius θ)

/-- The core runs in the rectangle. -/
theorem coreLevel_spec {θ : ℝ} (hθ : θ ∈ Icc (-π) π) :
    coreLevel θ ∈ Icc (0 : ℝ) 1 ∧ sheetPt θ (coreLevel θ) = core θ := by
  obtain ⟨R1, R2, -⟩ := holeRadius_bounds θ
  have hT := two_le_tentRadius θ
  have hd : 0 < tentRadius θ - holeRadius θ := by linarith
  refine ⟨⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩, ?_⟩
  rcases neck_or_flat hθ with h | ⟨hs, hc, -⟩
  · have hl : coreLevel θ = 1 / 2 := by
      rw [coreLevel, h, show 2 * holeRadius θ - holeRadius θ = holeRadius θ by ring]
      field_simp
    rw [sheetPt_eq_bandPt h, hl, sub_self, core]
  · have hr : sheetRadius θ (coreLevel θ) = 3 / 2 * holeRadius θ := by
      have e : coreLevel θ * (tentRadius θ - holeRadius θ) = holeRadius θ / 2 :=
        div_mul_cancel₀ _ hd.ne'
      rw [sheetRadius, hc]
      linear_combination e
    rw [sheetPt, hr, hs, mul_zero, core_eq]

/-- The core lies below the broken line. -/
theorem core_mem_nearPart (t : ℝ) : core t ∈ nearPart := by
  refine ⟨core_mem_surface t, ?_⟩
  have hn : core t 0 ^ 2 + core t 1 ^ 2 + core t 2 ^ 2 = ‖core t‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hlt : ‖core t‖ ^ 2 < 4 := by nlinarith [norm_core_lt t, norm_nonneg (core t)]
  rw [← sq_abs (core t 2)] at hn
  have h1 : core t 1 ≤ 2 := by nlinarith [sq_nonneg (core t 0), sq_nonneg |core t 2|]
  have h2 : |core t 2| ≤ 2 := by nlinarith [sq_nonneg (core t 0), sq_nonneg (core t 1)]
  linarith

variable {p : ℝ} {Φ : E3 → AddCircle p}

/-- **The lift on the rectangle.**  It jumps from one glued side to the other by the increase
round the core. -/
theorem exists_sheetLift (hΦ : ContinuousOn Φ nearPart) :
    ∃ g : ℝ × ℝ → ℝ, ContinuousOn g sheetBox ∧
      (∀ q ∈ sheetBox, (g q : AddCircle p) = Φ (sheetPt q.1 q.2)) ∧
      ∀ a ∈ Icc (0 : ℝ) 1, g (π, 1 - a) - g (-π, a) =
        liftIncrease (fun t => Φ (core t)) 0 (2 * π) := by
  have hp := pi_pos
  have hne : sheetBox.Nonempty := ⟨(0, 0), ⟨by linarith, hp.le⟩, le_rfl, zero_le_one⟩
  obtain ⟨g, hg, hgΦ⟩ := exists_continuousOn_lift_image (p := p) (b := fun q : ℝ × ℝ => q)
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc (-π) π).prod (convex_Icc (0 : ℝ) 1)) hne
    continuousOn_id Function.injective_id.injOn (Ω := fun q : ℝ × ℝ => Φ (sheetPt q.1 q.2))
    (by
      rw [image_id']
      exact hΦ.comp continuous_sheetPt.continuousOn fun q hq => sheetPt_mem hq.1 hq.2)
  rw [image_id'] at hg hgΦ
  refine ⟨g, hg, hgΦ, ?_⟩
  have hside : ∀ s : ℝ, s = π ∨ s = -π → ∀ a ∈ Icc (0 : ℝ) 1, (s, a) ∈ sheetBox := by
    rintro s (rfl | rfl) a ha
    · exact ⟨⟨by linarith, le_rfl⟩, ha⟩
    · exact ⟨⟨le_rfl, by linarith⟩, ha⟩
  have hconst : ∀ a ∈ Icc (0 : ℝ) 1, g (π, 1 - a) - g (-π, a) =
      g (π, 1 - 1 / 2) - g (-π, 1 / 2) := fun a ha =>
    AddCircle.sub_eq_sub_of_coe_sub_eq (p := p) isPreconnected_Icc
      (f := fun a => g (π, 1 - a)) (g := fun a => g (-π, a)) (c := 0)
      (hg.comp (by fun_prop) fun a ha => hside _ (Or.inl rfl) _
        ⟨by linarith [ha.2], by linarith [ha.1]⟩)
      (hg.comp (by fun_prop) fun a ha => hside _ (Or.inr rfl) _ ha)
      (fun a ha => by
        rw [hgΦ _ (hside _ (Or.inl rfl) _ ⟨by linarith [ha.2], by linarith [ha.1]⟩),
          hgΦ _ (hside _ (Or.inr rfl) _ ha), sheetPt_pi, sub_self]) ha
      (by norm_num)
  intro a ha
  rw [hconst a ha]
  have hcl : ContinuousOn (fun θ => (θ, coreLevel θ)) (Icc (-π) π) :=
    continuousOn_id.prodMk
      ((contDiff_holeRadius.continuous.div_const _).continuousOn.div
        (continuous_tentRadius.sub contDiff_holeRadius.continuous).continuousOn fun θ _ => by
          linarith [two_le_tentRadius θ, (holeRadius_bounds θ).2.1])
  have hend : ∀ θ : ℝ, θ = π ∨ θ = -π → coreLevel θ = 1 / 2 := by
    intro θ hθ
    have e1 := tentRadius_line (q := 0) (by norm_num) 0
    have e2 := holeRadius_line (q := 0) (by norm_num) 0
    simp only [arctan_zero, sub_zero, Int.cast_zero, zero_mul, add_zero] at e1 e2
    rcases hθ with rfl | rfl <;>
      simp [coreLevel, tentRadius, tentInv, holeRadius] at e1 e2 ⊢ <;> rw [e1, e2] <;> norm_num
  have hcont : Continuous fun t => Φ (core t) :=
    hΦ.comp_continuous contDiff_core.continuous core_mem_nearPart
  have hper : Function.Periodic (fun t => Φ (core t)) (2 * π) :=
    fun t => congrArg Φ (periodic_core t)
  have hk := liftIncrease_periodic hcont hper (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at hk
  rw [← hk, liftIncrease_eq (c := 0) (θ := fun θ => g (θ, coreLevel θ)) ?_ fun θ hθ => ?_]
  · rw [hend π (Or.inl rfl), hend (-π) (Or.inr rfl)]
    norm_num
  · rw [uIcc_of_le (by linarith)]
    exact hg.comp hcl fun θ hθ => ⟨hθ, (coreLevel_spec hθ).1⟩
  · rw [uIcc_of_le (by linarith)] at hθ
    rw [add_zero, hgΦ (θ, coreLevel θ) ⟨hθ, (coreLevel_spec hθ).1⟩, (coreLevel_spec hθ).2]

/-- **A lift below the broken line.**  If a function does not increase round the core it has a
lift on the surface below the broken line. -/
theorem exists_continuousOn_lift_nearPart (hΦ : ContinuousOn Φ nearPart)
    (h0 : liftIncrease (fun t => Φ (core t)) 0 (2 * π) = 0) :
    ∃ f : E3 → ℝ, ContinuousOn f nearPart ∧ ∀ x ∈ nearPart, (f x : AddCircle p) = Φ x := by
  classical
  obtain ⟨g, hg, hgΦ, hjump⟩ := exists_sheetLift hΦ
  set S := fun q : ℝ × ℝ => sheetPt q.1 q.2 with hS
  have hfib : ∀ q ∈ sheetBox, ∀ q' ∈ sheetBox, S q = S q' → g q = g q' := by
    intro q hq q' hq' h
    rcases eq_or_of_sheetPt_eq hq.1 hq'.1 hq.2 hq'.2 h with
      ⟨e1, e2⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · rw [Prod.ext e1 e2]
    · have := hjump q'.2 hq'.2
      rw [← Prod.eta q, ← Prod.eta q', e1, e2, e3]
      linarith
    · have := hjump q.2 hq.2
      rw [← Prod.eta q, ← Prod.eta q', e1, e2, show q'.2 = 1 - q.2 by linarith]
      linarith
  let f : E3 → ℝ := fun x => g (Function.invFunOn S sheetBox x)
  have hf : ∀ q ∈ sheetBox, f (S q) = g q := fun q hq =>
    hfib _ (Function.invFunOn_mem ⟨q, hq, rfl⟩) q hq (Function.invFunOn_eq ⟨q, hq, rfl⟩)
  refine ⟨f, ?_, fun x hx => ?_⟩
  · have : CompactSpace sheetBox :=
      isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
    let T : sheetBox → nearPart := fun q => ⟨S q, sheetPt_mem q.2.1 q.2.2⟩
    have hTc : Continuous T := (continuous_sheetPt.comp continuous_subtype_val).subtype_mk _
    have hTs : Function.Surjective T := fun x => by
      obtain ⟨q, hq, hqx⟩ := image_sheetPt.symm.subset x.2
      exact ⟨⟨q, hq⟩, Subtype.ext hqx⟩
    rw [continuousOn_iff_continuous_domRestrict,
      (hTc.isClosedMap.isQuotientMap hTc hTs).continuous_iff]
    refine (continuousOn_iff_continuous_domRestrict.1 hg).congr fun q => ?_
    exact (hf q q.2).symm
  · obtain ⟨q, hq, rfl⟩ := image_sheetPt.symm.subset hx
    rw [hf q hq]
    exact hgΦ q hq

/-- Next to the neck the outer side of the rectangle is the band or the edge line. -/
theorem sheetPt_outer {q θ : ℝ} (k : ℤ) (he : θ = π - arctan q + k * (2 * π))
    (hθ : θ ∈ Icc (-π) π) (hq : |q| ≤ 3) :
    (|q| ≤ 1 / 4 → sheetPt θ 1 = bandPt θ (1 / 2)) ∧
      (1 / 10 ≤ |q| → sheetPt θ 1 = vec 0 (-2) (2 * q)) := by
  subst he
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [sheetPt_eq_bandPt (by rw [tentRadius_line hq, holeRadius_line h])]
    norm_num
  · have hsin : sin (twist (π - arctan q + k * (2 * π))) = 0 := by
      rw [twist_add_int_mul, sin_add_int_mul_pi, ← neckTwist, sin_neckTwist h, mul_zero]
    have hcos : cos (twist (π - arctan q + k * (2 * π))) = 1 := by
      nlinarith [sin_sq_add_cos_sq (twist (π - arctan q + k * (2 * π))), cos_twist_nonneg hθ]
    have hr : sheetRadius (π - arctan q + k * (2 * π)) 1 = 2 * √(1 + q ^ 2) := by
      rw [sheetRadius, hcos, tentRadius_line hq]; ring
    have hs : √(1 + q ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
    rw [sheetPt, hr, hsin, mul_zero, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi,
      cos_pi_sub_arctan, sin_pi_sub_arctan]
    congr 1 <;> field_simp

/-- The angle along the broken line. -/
def tentAngle (t : ℝ) : ℝ := Complex.arg ⟨4 - |t|, t⟩

/-- The broken line is the outer side of the rectangle. -/
theorem tentAngle_spec {t : ℝ} (ht : |t| ≤ 6) :
    |tentAngle t| ≤ π - 1 / 16 ∧ sheetPt (tentAngle t) 1 = tentPt t := by
  set θ := tentAngle t with hθ
  set w : ℂ := ⟨4 - |t|, t⟩ with hw
  have e1 : ‖w‖ * cos θ = 4 - |t| := Complex.norm_mul_cos_arg w
  have e2 : ‖w‖ * sin θ = t := Complex.norm_mul_sin_arg w
  have hn : 0 < ‖w‖ := by
    rw [norm_pos_iff]
    intro h
    rw [Complex.ext_iff] at h
    simp [hw] at h
    rw [h.2, abs_zero] at h
    norm_num at h
  have habs : ‖w‖ * |sin θ| = |t| := by rw [← abs_of_pos hn, ← abs_mul, e2]
  have hlim : |θ| ≤ π - 1 / 16 := by
    refine abs_le_of_cone ((Complex.abs_arg_le_pi w).trans (by linarith))
      (le_of_not_gt fun h => ?_)
    have := mul_lt_mul_of_pos_left h hn
    linarith [abs_nonneg t]
  refine ⟨hlim, ?_⟩
  have hT : tentRadius θ = ‖w‖ := by
    have : ‖w‖ * tentInv θ = 1 := by
      rw [tentInv, mul_max_of_nonneg _ _ hn.le, max_eq_left] <;> linarith
    rw [tentRadius, inv_eq_iff_eq_inv]
    exact (eq_inv_of_mul_eq_one_right this)
  have hz := twist_eq_zero hlim
  have hr : sheetRadius θ 1 = ‖w‖ := by
    rw [sheetRadius, hz, cos_zero, hT]; ring
  rw [sheetPt, hr, hz, sin_zero, mul_zero, e1, e2, tentPt]

/-- The angle along the broken line is continuous. -/
theorem continuous_tentAngle : Continuous tentAngle := by
  have hc : Continuous fun t : ℝ => (⟨4 - |t|, t⟩ : ℂ) :=
    (Complex.equivRealProdCLM.symm.continuous).comp
      ((continuous_const.sub continuous_abs).prodMk continuous_id)
  refine continuous_iff_continuousAt.2 fun t => ?_
  refine (Complex.continuousAt_arg ?_).comp hc.continuousAt
  rw [Complex.mem_slitPlane_iff]
  rcases eq_or_ne t 0 with rfl | h
  · exact Or.inl (by norm_num)
  · exact Or.inr h

/-- Outside the turn round the hole the kink is the outer side of the rectangle. -/
theorem kink_eq_sheetPt {t : ℝ} (ht : |t| ≤ 6) {k : ℤ} (hk : k = 1 ∨ k = -1)
    (hθ : turn t + k * (2 * π) ∈ Icc (-π) π) : kink t = sheetPt (turn t + k * (2 * π)) 1 := by
  rcases le_or_gt (1 / 4) |t| with h4 | h4
  · obtain ⟨j, hj⟩ : ∃ j : ℤ, turn t = π - arctan (t / 2) + j * (2 * π) := by
      rcases le_abs.1 h4 with h' | h'
      · exact ⟨-1, turn_of_ge (by linarith)⟩
      · exact ⟨0, by rw [turn_of_le (by linarith)]; simp⟩
    rw [kink_eq_line h4, (sheetPt_outer (q := t / 2) (j + k) (by rw [hj]; push_cast; ring) hθ
      (by rw [abs_div, abs_two]; linarith)).2 (by rw [abs_div, abs_two]; linarith)]
    ring_nf
  · have e1 : turn (-(1 / 4)) = π + arctan (1 / 8) := by
      rw [turn_of_le (by norm_num), show -(1 / 4 : ℝ) / 2 = -(1 / 8) by norm_num, arctan_neg]
      ring
    have e2 : turn (1 / 4) = -(π + arctan (1 / 8)) := by
      rw [turn_of_ge (by norm_num), show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num]; push_cast; ring
    obtain ⟨t1, t2⟩ := abs_lt.1 h4
    have b1 := (strictAnti_turn t1).le
    have b2 := (strictAnti_turn t2).le
    rw [e1] at b1
    rw [e2] at b2
    obtain ⟨θ1, θ2⟩ := hθ
    set x := -(k : ℝ) * π - turn t with hx
    have hxb : |x| ≤ arctan (1 / 8) := by
      have h0 : 0 ≤ arctan (1 / 8 : ℝ) := by
        rw [← arctan_zero]; exact arctan_strictMono.monotone (by norm_num)
      rw [abs_le, hx]
      rcases hk with rfl | rfl <;> push_cast at θ1 θ2 ⊢ <;> constructor <;> linarith
    have hq : arctan (tan x) = x :=
      arctan_tan (by linarith [(abs_le.1 hxb).1, (arctan_mem_Ioo (1 / 8)).2])
        (by linarith [(abs_le.1 hxb).2, (arctan_mem_Ioo (1 / 8)).2])
    have hqb : |tan x| ≤ 1 / 8 := by
      rw [← hq] at hxb
      obtain ⟨x1, x2⟩ := abs_le.1 hxb
      rw [← arctan_neg] at x1
      exact abs_le.2 ⟨arctan_strictMono.le_iff_le.1 x1, arctan_strictMono.le_iff_le.1 x2⟩
    obtain ⟨m, hm⟩ : ∃ m : ℤ, turn t + k * (2 * π) = π - arctan (tan x) + m * (2 * π) := by
      rw [hq, hx]
      rcases hk with rfl | rfl
      · exact ⟨0, by push_cast; ring⟩
      · exact ⟨-1, by push_cast; ring⟩
    rw [(sheetPt_outer m hm ⟨θ1, θ2⟩ (by linarith)).1 (by linarith),
      kink_eq_bandPt (by linarith), bandPt_add_int_mul]
    rcases hk with rfl | rfl <;> norm_num

/-- **The increase along the kink.**  It is the increase along the broken line less twice the
increase round the core. -/
theorem liftIncrease_kink (hΦ : ContinuousOn Φ nearPart) :
    liftIncrease (fun t => Φ (kink t)) (-6) 6 = liftIncrease (fun t => Φ (tentPt t)) (-6) 6 -
      2 * liftIncrease (fun t => Φ (core t)) 0 (2 * π) := by
  have hp := pi_pos
  obtain ⟨g, hg, hgΦ, hjump⟩ := exists_sheetLift hΦ
  have ha5 : 0 < arctan (1 / 5 : ℝ) := by
    rw [← arctan_zero]; exact arctan_strictMono (by norm_num)
  obtain ⟨τ, hτ, hτe⟩ := exists_turn_eq (θ := π) (by rw [abs_of_pos hp]; linarith)
  obtain ⟨σ, hσ, hσe⟩ := exists_turn_eq (θ := -π) (by rw [abs_neg, abs_of_pos hp]; linarith)
  obtain ⟨τ1, τ2⟩ := abs_le.1 hτ
  obtain ⟨σ1, σ2⟩ := abs_le.1 hσ
  have hts : τ ≤ σ := strictAnti_turn.le_iff_ge.1 (by rw [hτe, hσe]; linarith)
  have hbound : ∀ t, |turn t| < 3 * π / 2 := abs_turn_lt
  -- the three pieces
  have hmem1 : ∀ t ∈ Icc (-6) τ, turn t + ((-1 : ℤ) : ℝ) * (2 * π) ∈ Icc (-π) π := by
    intro t ht
    have := strictAnti_turn.antitone ht.2
    rw [hτe] at this
    push_cast
    constructor <;> linarith [(abs_lt.1 (hbound t)).2]
  have hmem3 : ∀ t ∈ Icc σ 6, turn t + ((1 : ℤ) : ℝ) * (2 * π) ∈ Icc (-π) π := by
    intro t ht
    have := strictAnti_turn.antitone ht.1
    rw [hσe] at this
    push_cast
    constructor <;> linarith [(abs_lt.1 (hbound t)).1]
  have hmem2 : ∀ t ∈ Icc τ σ, turn t ∈ Icc (-π) π := fun t ht => by
    have h1 := strictAnti_turn.antitone ht.1
    have h2 := strictAnti_turn.antitone ht.2
    rw [hτe] at h1
    rw [hσe] at h2
    exact ⟨h2, h1⟩
  have htc := contDiff_turn.continuous
  have i1 : liftIncrease (fun t => Φ (kink t)) (-6) τ =
      g (-π, 1) - g (turn (-6) + ((-1 : ℤ) : ℝ) * (2 * π), 1) := by
    rw [liftIncrease_eq (c := 0)
      (θ := fun t => g (turn t + ((-1 : ℤ) : ℝ) * (2 * π), 1)) ?_ fun t ht => ?_]
    · simp only [hτe]
      congr 3
      push_cast
      ring
    · rw [uIcc_of_le (by linarith)]
      exact hg.comp (by fun_prop) fun t ht => ⟨hmem1 t ht, zero_le_one, le_rfl⟩
    · rw [uIcc_of_le (by linarith)] at ht
      rw [add_zero, hgΦ (turn t + ((-1 : ℤ) : ℝ) * (2 * π), 1) ⟨hmem1 t ht, zero_le_one, le_rfl⟩,
        ← kink_eq_sheetPt (abs_le.2 ⟨ht.1, by linarith [ht.2]⟩) (Or.inr rfl) (hmem1 t ht)]
  have i2 : liftIncrease (fun t => Φ (kink t)) τ σ = g (-π, 0) - g (π, 0) := by
    rw [liftIncrease_eq (c := 0) (θ := fun t => g (turn t, 0)) ?_ fun t ht => ?_]
    · simp only [hτe, hσe]
    · rw [uIcc_of_le hts]
      exact hg.comp (by fun_prop) fun t ht => ⟨hmem2 t ht, le_rfl, zero_le_one⟩
    · rw [uIcc_of_le hts] at ht
      rw [add_zero, hgΦ (turn t, 0) ⟨hmem2 t ht, le_rfl, zero_le_one⟩, sheetPt_zero,
        kink_eq_bandPt (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
  have i3 : liftIncrease (fun t => Φ (kink t)) σ 6 =
      g (turn 6 + ((1 : ℤ) : ℝ) * (2 * π), 1) - g (π, 1) := by
    rw [liftIncrease_eq (c := 0)
      (θ := fun t => g (turn t + ((1 : ℤ) : ℝ) * (2 * π), 1)) ?_ fun t ht => ?_]
    · simp only [hσe]
      congr 3
      push_cast
      ring
    · rw [uIcc_of_le (by linarith)]
      exact hg.comp (by fun_prop) fun t ht => ⟨hmem3 t ht, zero_le_one, le_rfl⟩
    · rw [uIcc_of_le (by linarith)] at ht
      rw [add_zero, hgΦ (turn t + ((1 : ℤ) : ℝ) * (2 * π), 1) ⟨hmem3 t ht, zero_le_one, le_rfl⟩,
        ← kink_eq_sheetPt (abs_le.2 ⟨by linarith [ht.1], ht.2⟩) (Or.inl rfl) (hmem3 t ht)]
  have htent : ∀ t ∈ Icc (-6 : ℝ) 6, tentAngle t ∈ Icc (-π) π := fun t ht => by
    obtain ⟨h1, h2⟩ := abs_le.1 (tentAngle_spec (abs_le.2 ⟨ht.1, ht.2⟩)).1
    exact ⟨by linarith, by linarith⟩
  have i0 : liftIncrease (fun t => Φ (tentPt t)) (-6) 6 =
      g (tentAngle 6, 1) - g (tentAngle (-6), 1) := by
    rw [liftIncrease_eq (c := 0) (θ := fun t => g (tentAngle t, 1)) ?_ fun t ht => ?_]
    · rw [uIcc_of_le (by norm_num)]
      exact hg.comp (continuous_tentAngle.prodMk continuous_const).continuousOn
        fun t ht => ⟨htent t ht, zero_le_one, le_rfl⟩
    · rw [uIcc_of_le (by norm_num)] at ht
      rw [add_zero, hgΦ (tentAngle t, 1) ⟨htent t ht, zero_le_one, le_rfl⟩,
        (tentAngle_spec (abs_le.2 ⟨ht.1, ht.2⟩)).2]
  have hends : ∀ (t : ℝ) (k : ℤ), k = 1 ∨ k = -1 → |t| = 6 →
      turn t + k * (2 * π) ∈ Icc (-π) π → turn t + k * (2 * π) = tentAngle t := by
    intro t k hk ht hmem
    have h6 : |t| ≤ 6 := ht.le
    obtain ⟨hb, he⟩ := tentAngle_spec h6
    have hpt : tentPt t = kink t := by
      rw [kink_eq_line (by rw [ht]; norm_num), tentPt, ht]
      norm_num
    rw [hpt, kink_eq_sheetPt h6 hk hmem] at he
    obtain ⟨b1, b2⟩ := abs_le.1 hb
    rcases eq_or_of_sheetPt_eq ⟨by linarith, by linarith⟩ hmem ⟨zero_le_one, le_rfl⟩
      ⟨zero_le_one, le_rfl⟩ he with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact e.symm
    · linarith
    · linarith
  rw [← hends 6 1 (Or.inl rfl) (by norm_num) (hmem3 6 ⟨by linarith, le_rfl⟩),
    ← hends (-6) (-1) (Or.inr rfl) (by norm_num) (hmem1 (-6) ⟨le_rfl, by linarith⟩)] at i0
  have hkc : ContinuousOn (fun t => Φ (kink t)) (Icc (-6) 6) := by
    refine hΦ.comp contDiff_kink.continuous.continuousOn fun t ht => ?_
    refine ⟨edge_subset_surface (range_kink ▸ mem_range_self t), ?_⟩
    rcases le_or_gt (1 / 4) |t| with h | h
    · rw [kink_eq_line h]
      simp only [vec_one, vec_two]
      linarith [abs_le.2 ⟨ht.1, ht.2⟩]
    · obtain ⟨r1, r2⟩ := planeRadius_bounds (θ := turn t) (a := -1 / 2) (by norm_num [abs_le])
      rw [kink_eq_bandPt (by linarith)]
      simp only [bandPt, vec_one, vec_two, abs_mul, abs_of_pos (lt_of_lt_of_le one_pos r1)]
      have hcs : cos (turn t) + |sin (turn t)| ≤ 8 / 5 := by
        nlinarith [sin_sq_add_cos_sq (turn t), sq_abs (sin (turn t)),
          sq_nonneg (cos (turn t) - |sin (turn t)|), abs_nonneg (sin (turn t))]
      nlinarith
  rw [i0, ← liftIncrease_add_adjacent (a := -6) (b := τ) (c := 6) (by linarith) (by linarith) hkc,
    ← liftIncrease_add_adjacent hts (by linarith : σ ≤ 6)
      (hkc.mono (Icc_subset_Icc_left (by linarith))), i1, i2, i3]
  have j1 := hjump 1 ⟨zero_le_one, le_rfl⟩
  have j0 := hjump 0 ⟨le_rfl, zero_le_one⟩
  rw [sub_self] at j1
  rw [sub_zero] at j0
  linarith

end Knot.GordonLitherland.Crosscap
