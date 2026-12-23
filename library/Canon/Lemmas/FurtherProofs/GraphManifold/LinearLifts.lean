/-
Lifts to the line of the action of linear maps on the directions in the plane.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber

/-!
# Lifts of linear maps

A linear map `z ↦ α z + β conj z` of the plane with `‖β‖ < ‖α‖` permutes the directions.  The
directions are the points of a circle, and the map has lifts to the line.  Elliptic maps have lifts
that are conjugate to translations.

## Main definition

* `GraphManifold.IsLift`: lifts of linear maps of the plane.

## Main results

* `GraphManifold.exists_isLift`: a linear map that turns no direction backwards has a lift between
  the identity and the translation by one.
* `GraphManifold.IsLift.exists_eq_conj`: elliptic maps.
-/

noncomputable section

open Complex CircleDeg1Lift ComplexConjugate Function
open Real (pi)

namespace FurtherProofs.GraphManifold

/-- The unit vector of angle `π x`. -/
def direction (x : ℝ) : ℂ :=
  exp (pi * x * I)

theorem norm_direction (x : ℝ) : ‖direction x‖ = 1 := by
  rw [direction, ← ofReal_mul, norm_exp_ofReal_mul_I]

theorem direction_add (x y : ℝ) : direction (x + y) = direction x * direction y := by
  simp only [direction, ← exp_add, ofReal_add]
  ring_nf

theorem direction_one : direction 1 = -1 := by
  rw [direction, ofReal_one, mul_one, exp_pi_mul_I]

theorem direction_int (n : ℤ) : direction (2 * n) = 1 := by
  rw [direction, exp_eq_one_iff]
  exact ⟨n, by push_cast; ring⟩

theorem conj_direction (x : ℝ) : conj (direction x) = direction (-x) := by
  rw [direction, direction, ← exp_conj]
  simp

theorem direction_im (x : ℝ) : (direction x).im = Real.sin (pi * x) := by
  rw [direction, ← ofReal_mul, exp_ofReal_mul_I_im]

theorem direction_re (x : ℝ) : (direction x).re = Real.cos (pi * x) := by
  rw [direction, ← ofReal_mul, exp_ofReal_mul_I_re]

/-- The map `f` of the line lifts the action of `z ↦ α z + β conj z` on the directions. -/
def IsLift (α β : ℂ) (f : CircleDeg1Liftˣ) : Prop :=
  ∀ x : ℝ, ∃ r : ℝ, 0 < r ∧ α * direction x + β * conj (direction x) = r * direction (f x)

variable {α β α' β' κ : ℂ} {f g h : CircleDeg1Liftˣ} {s x y : ℝ}

theorem isLift_translate (s : ℝ) : IsLift (direction s) 0 (translate (.ofAdd s)) := fun x =>
  ⟨1, one_pos, by rw [zero_mul, add_zero, ofReal_one, one_mul, translate_apply, direction_add]⟩

/-- The composite of lifts lifts the composite. -/
theorem IsLift.mul (hf : IsLift α β f) (hg : IsLift α' β' g) :
    IsLift (α * α' + β * conj β') (α * β' + β * conj α') (f * g) := fun x => by
  obtain ⟨r, hr, h1⟩ := hg x
  obtain ⟨r', hr', h2⟩ := hf (g x)
  refine ⟨r * r', mul_pos hr hr', ?_⟩
  have h3 := congrArg conj h1
  simp only [map_add, map_mul, conj_conj, conj_ofReal] at h3
  rw [Units.val_mul, CircleDeg1Lift.mul_apply, ofReal_mul, mul_assoc, ← h2]
  linear_combination α * h1 + β * h3

/-- The angle between the images of two directions. -/
theorem sin_map_sub_map {r r' a b : ℝ}
    (hx : α * direction x + β * conj (direction x) = r * direction a)
    (hy : α * direction y + β * conj (direction y) = r' * direction b) :
    r * r' * Real.sin (pi * (b - a)) = (‖α‖ ^ 2 - ‖β‖ ^ 2) * Real.sin (pi * (y - x)) := by
  have h1 := congrArg Complex.im (congrArg₂ (fun a b => conj a * b) hx hy)
  have h2 : ∀ a b : ℝ, (conj (direction a) * direction b).im = Real.sin (pi * (b - a)) :=
    fun a b => by rw [conj_direction, ← direction_add, direction_im, neg_add_eq_sub]
  have h3 : conj ((r : ℂ) * direction a) * ((r' : ℂ) * direction b) =
      ((r * r' : ℝ) : ℂ) * (conj (direction a) * direction b) := by
    rw [map_mul, conj_ofReal, ofReal_mul]
    ring
  rw [h3, im_ofReal_mul, h2] at h1
  rw [← h1, ← h2, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [mul_im, mul_re, add_re, add_im, conj_re, conj_im, map_add, map_mul]
  ring

/-- Maps close to conformal ones have lifts close to the identity. -/
theorem exists_isLift_one (hκ : ‖κ‖ < 1) :
    ∃ h : CircleDeg1Liftˣ, IsLift 1 κ h ∧ ∀ x, |h x - x| < 1 / 2 := by
  have hpi := Real.pi_pos
  let w : ℝ → ℂ := fun x => 1 + κ * direction (-(2 * x))
  have hw : ∀ x, 0 < (w x).re := fun x => by
    have h1 := (abs_le.1 (abs_re_le_norm (κ * direction (-(2 * x))))).1
    rw [norm_mul, norm_direction, mul_one] at h1
    rw [add_re, one_re]
    linarith
  have hc : Continuous fun x => arg (w x) := continuous_iff_continuousAt.2 fun x =>
    (continuousAt_arg (.inl (hw x))).comp (by unfold w direction; fun_prop)
  have hlt : ∀ x, |arg (w x) / pi| < 1 / 2 := fun x => by
    have h1 := abs_arg_lt_pi_div_two_iff.2 (.inl (hw x))
    rw [abs_div, abs_of_pos hpi, div_lt_iff₀ hpi]
    linarith
  have hr : ∀ x, 1 * direction x + κ * conj (direction x) =
      ‖w x‖ * direction (x + arg (w x) / pi) := fun x => by
    have h1 : direction (arg (w x) / pi) = exp (arg (w x) * I) := by
      rw [direction, ofReal_div, mul_div_cancel₀ _ (ofReal_ne_zero.2 hpi.ne')]
    have h2 : conj (direction x) = direction x * direction (-(2 * x)) := by
      rw [conj_direction, ← direction_add]
      ring_nf
    rw [direction_add, h1, mul_left_comm, norm_mul_exp_arg_mul_I, h2]
    ring
  have hmono : StrictMono fun x => x + arg (w x) / pi := fun x y hxy => by
    change x + arg (w x) / pi < y + arg (w y) / pi
    have h1 := abs_lt.1 (hlt x)
    have h2 := abs_lt.1 (hlt y)
    by_contra! hle
    have h3 : 0 < Real.sin (pi * (y - x)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi (sub_pos.2 hxy)) (by nlinarith)
    have h4 := sin_map_sub_map (hr x) (hr y)
    have h5 : Real.sin (pi * (y + arg (w y) / pi - (x + arg (w x) / pi))) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith)
    have h6 : 0 < ‖(1 : ℂ)‖ ^ 2 - ‖κ‖ ^ 2 := by
      rw [norm_one]
      nlinarith [norm_nonneg κ]
    nlinarith [mul_pos h6 h3, mul_nonneg (norm_nonneg (w x)) (norm_nonneg (w y))]
  let h : CircleDeg1Lift := ⟨⟨fun x => x + arg (w x) / pi, hmono.monotone⟩, fun x => by
    have h1 : w (x + 1) = w x := by
      have h2 : direction (-(2 * (x + 1))) = direction (-(2 * x)) := by
        rw [show -(2 * (x + 1)) = -(2 * x) + 2 * (-1 : ℤ) by push_cast; ring, direction_add,
          direction_int, mul_one]
      simp only [w, h2]
    change x + 1 + arg (w (x + 1)) / pi = x + arg (w x) / pi + 1
    rw [h1]
    ring⟩
  obtain ⟨u, hu⟩ : IsUnit h := isUnit_iff_bijective.2 ⟨hmono.injective,
    h.continuous_iff_surjective.1 (continuous_id.add (hc.div_const _))⟩
  have hux : ∀ x, u x = x + arg (w x) / pi := fun x => by rw [hu]; rfl
  refine ⟨u, fun x => ⟨‖w x‖, norm_pos_iff.2 fun h0 => ?_, ?_⟩, fun x => ?_⟩
  · have := hw x
    simp [h0] at this
  · rw [hux, hr]
  · rw [hux, add_sub_cancel_left]
    exact hlt x

/-- Angles of one direction differ by an even number. -/
theorem eq_of_mul_direction_eq {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : (r : ℂ) * direction x = r' * direction y) (hxy : |x - y| < 2) : x = y := by
  have h1 := congrArg norm h
  rw [norm_mul, norm_mul, norm_direction, norm_direction, mul_one, mul_one, norm_real, norm_real,
    Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hr'.le] at h1
  rw [h1] at h
  have h2 : direction (x - y) = 1 := by
    rw [sub_eq_add_neg, direction_add, mul_left_cancel₀ (ofReal_ne_zero.2 hr'.ne') h,
      ← direction_add, add_neg_cancel]
    simpa using direction_int 0
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h2
  have h3 : x - y = 2 * n := by
    have h4 : ((pi * (x - y) : ℝ) : ℂ) * I = ((pi * (2 * n) : ℝ) : ℂ) * I := by
      rw [ofReal_mul, hn]
      push_cast
      ring
    exact mul_left_cancel₀ Real.pi_ne_zero (ofReal_injective (mul_right_cancel₀ I_ne_zero h4))
  rw [h3, abs_mul, abs_two, mul_lt_iff_lt_one_right two_pos, ← Int.cast_abs] at hxy
  have h5 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hxy)
  rw [h5, Int.cast_zero, mul_zero, sub_eq_zero] at h3
  exact h3

/-- Close lifts of one linear map are equal. -/
theorem IsLift.eq (hf : IsLift α β f) (hg : IsLift α β g) (h : ∀ x, |f x - g x| < 2) : f = g :=
  Units.ext <| CircleDeg1Lift.ext fun x => by
    obtain ⟨r, hr, h1⟩ := hf x
    obtain ⟨r', hr', h2⟩ := hg x
    exact eq_of_mul_direction_eq hr hr' (h1.symm.trans h2) (h x)

/-- A linear map that turns no direction backwards has a lift between the identity and the
translation by one. -/
theorem exists_isLift (hβ : ‖β‖ ≤ α.im) (hα : 0 < α.im) (hlt : ‖β‖ < ‖α‖) :
    ∃ f : CircleDeg1Liftˣ, IsLift α β f ∧ ∀ x, x ≤ f x ∧ f x ≤ x + 1 := by
  have hpi := Real.pi_pos
  have hα0 : α ≠ 0 := fun h0 => by simp [h0] at hα
  obtain ⟨h, hh, hd⟩ := exists_isLift_one (κ := β / α) (by
    rwa [norm_div, div_lt_one (norm_pos_iff.2 hα0)])
  have harg : 0 < arg α / pi ∧ arg α / pi < 1 :=
    ⟨div_pos ((arg_nonneg_iff.2 hα.le).lt_of_ne fun h0 => hα.ne' (arg_eq_zero_iff.1 h0.symm).2) hpi,
      (div_lt_one hpi).2 (arg_lt_pi_iff.2 (.inr hα.ne'))⟩
  have hf : IsLift α β (translate (.ofAdd (arg α / pi)) * h) := fun x => by
    obtain ⟨r, hr, h1⟩ := hh x
    refine ⟨‖α‖ * r, mul_pos (norm_pos_iff.2 hα0) hr, ?_⟩
    have h2 : direction (arg α / pi) = exp (arg α * I) := by
      rw [direction, ofReal_div, mul_div_cancel₀ _ (ofReal_ne_zero.2 hpi.ne')]
    rw [Units.val_mul, CircleDeg1Lift.mul_apply, translate_apply, direction_add, h2, ofReal_mul,
      mul_mul_mul_comm, norm_mul_exp_arg_mul_I, ← h1, one_mul, mul_add, ← mul_assoc,
      mul_div_cancel₀ _ hα0]
  refine ⟨_, hf, fun x => ?_⟩
  obtain ⟨r, hr, h1⟩ := hf x
  have h2 := abs_lt.1 (hd x)
  have h3 : (translate (.ofAdd (arg α / pi)) * h : CircleDeg1Liftˣ) x = arg α / pi + h x := rfl
  rw [h3] at h1 ⊢
  have h4 : 0 ≤ Real.sin (pi * (arg α / pi + h x - x)) := by
    have h5 := congrArg (fun z => (z * direction (-x)).im) h1
    simp only [mul_assoc, ← direction_add, im_ofReal_mul, conj_direction, add_mul, direction_im,
      add_neg_cancel, ← sub_eq_add_neg] at h5
    have h6 := (abs_le.1 (abs_im_le_norm (β * direction (-x - x)))).1
    rw [norm_mul, norm_direction, mul_one] at h6
    have h7 : direction 0 = 1 := by simpa using direction_int 0
    rw [h7, mul_one, add_im] at h5
    exact nonneg_of_mul_nonneg_right (by linarith) hr
  constructor <;> by_contra! hcon
  · exact h4.not_gt (Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith))
  · rw [← Real.sin_sub_two_pi] at h4
    exact h4.not_gt (Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith))

/-- **Elliptic maps have lifts that are conjugate to translations.** -/
theorem IsLift.exists_eq_conj (hf : IsLift α β f) (hdet : ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1) (hs : 0 < s)
    (hs' : s < 1) (hre : α.re = Real.cos (pi * s)) (him : 0 < α.im)
    (hd : ∀ x, x ≤ f x ∧ f x ≤ x + 2) :
    ∃ h : CircleDeg1Liftˣ, f = h * translate (.ofAdd s) * h⁻¹ := by
  have hsin : 0 < Real.sin (pi * s) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs) (by nlinarith [Real.pi_pos])
  have hβ : ‖β‖ ^ 2 = α.im ^ 2 - Real.sin (pi * s) ^ 2 := by
    rw [← normSq_eq_norm_sq α, normSq_apply, hre] at hdet
    nlinarith [Real.sin_sq_add_cos_sq (pi * s)]
  set S : ℝ := Real.sin (pi * s) + α.im with hS
  have hS0 : 0 < S := by positivity
  have hSC : (S : ℂ) ≠ 0 := ofReal_ne_zero.2 hS0.ne'
  have hdir : direction s = α.re + Real.sin (pi * s) * I := by
    rw [← re_add_im (direction s), direction_re, direction_im, hre]
  obtain ⟨h, hh, hhd⟩ := exists_isLift_one (κ := I * β / S) (by
    rw [norm_div, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hS0.le,
      div_lt_one hS0]
    exact lt_of_pow_lt_pow_left₀ 2 hS0.le (by nlinarith))
  have h1 := hf.mul hh
  have h2 := hh.mul (isLift_translate s)
  have hβC : β * conj β = (α.im ^ 2 - Real.sin (pi * s) ^ 2 : ℝ) := by
    rw [mul_conj, normSq_eq_norm_sq, hβ]
  have e1 : α * 1 + β * conj (I * β / S) = 1 * direction s + I * β / S * conj 0 := by
    have h3 : β * conj (I * β / S) = -I * (β * conj β) / S := by
      rw [map_div₀, map_mul, conj_I, conj_ofReal]
      ring
    rw [h3, hβC, hdir, map_zero, mul_zero, add_zero, one_mul, mul_one]
    field_simp
    nth_rewrite 1 [← re_add_im α]
    rw [hS]
    push_cast
    ring
  have e2 : α * (I * β / S) + β * conj 1 = 1 * 0 + I * β / S * conj (direction s) := by
    rw [hdir, map_one, mul_zero, zero_add, mul_one, map_add, map_mul, conj_ofReal, conj_ofReal,
      conj_I]
    field_simp
    nth_rewrite 1 [← re_add_im α]
    rw [hS, ofReal_add]
    linear_combination (β * (Real.sin (pi * s) + α.im)) * I_sq
  rw [e1, e2] at h1
  refine ⟨h, eq_mul_inv_of_mul_eq (h1.eq h2 fun x => ?_)⟩
  have h3 := hd (h x)
  have h4 : h x ≤ h (s + x) := (h : CircleDeg1Lift).monotone (by linarith)
  have h5 : h (s + x) ≤ h x + 1 := by
    rw [← (h : CircleDeg1Lift).map_add_one]
    exact (h : CircleDeg1Lift).monotone (by linarith)
  have h6 : h x ≠ h (s + x) := fun h0 => by
    have := (isUnit_iff_bijective.1 h.isUnit).1 h0
    linarith
  change |f (h x) - h (s + x)| < 2
  rw [abs_lt]
  constructor <;> [linarith; skip]
  linarith [h4.lt_of_ne h6]

/-- Maps with an eigenvalue of absolute value one have lifts that move a point by an integer. -/
theorem IsLift.exists_map_eq (hf : IsLift α β f) (hβ : ‖β‖ = α.im) (him : 0 < α.im) :
    ∃ (x r : ℝ), 0 < r ∧ α.re * direction x = r * direction (f x) := by
  have hβ0 : β ≠ 0 := norm_pos_iff.1 (hβ ▸ him)
  let ω : ℂ := -(α.im * I) / β
  have hω : ‖ω‖ = 1 := by
    rw [norm_div, norm_neg, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg him.le, hβ,
      div_self him.ne']
  have hx : direction (arg ω / pi) = ω := by
    rw [direction, ofReal_div, mul_div_cancel₀ _ (ofReal_ne_zero.2 Real.pi_ne_zero)]
    simpa [hω] using norm_mul_exp_arg_mul_I ω
  obtain ⟨r, hr, h1⟩ := hf (-(arg ω / pi / 2))
  refine ⟨_, r, hr, h1.symm.trans ?_ |>.symm⟩
  have h2 : conj (direction (-(arg ω / pi / 2))) = ω * direction (-(arg ω / pi / 2)) := by
    rw [conj_direction, neg_neg, ← hx, ← direction_add, hx]
    ring_nf
  rw [h2, ← mul_assoc, ← add_mul, mul_div_cancel₀ _ hβ0]
  linear_combination -direction (-(arg ω / pi / 2)) * re_add_im α

end FurtherProofs.GraphManifold
