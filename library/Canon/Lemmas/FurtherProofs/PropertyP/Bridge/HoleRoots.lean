/-
Roots of the quotients of functions which vanish along the same surfaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Roots

/-!
# Roots of quotients of holes

Two complex functions without zeros give the same covering if their quotient is a square.  This is
so for homotopic functions, and for functions whose values are never on opposite rays.  For the
function which vanishes along a fibre of a map to the circle it is seen in terms of half of the
angle.

## Main definitions

* `FurtherProofs.PropertyP.IsSquareTimes U F G`: on `U` the function `G` is a square times `F`.

## Main results

* `FurtherProofs.PropertyP.IsSquareTimes.of_homotopy`: homotopic functions.
* `FurtherProofs.PropertyP.IsSquareTimes.of_slitPlane`,
  `FurtherProofs.PropertyP.IsSquareTimes.of_im`: functions with values in one half of the plane.
* `FurtherProofs.PropertyP.isSquareTimes_hole`: functions which vanish along fibres.
* `FurtherProofs.PropertyP.isSquareTimes_cutHoles`: three holes are moved to different times.
-/

open Set

noncomputable section

namespace FurtherProofs.PropertyP

variable {W : Type*} [TopologicalSpace W] {U : Set W} {F F' G G' K : W → ℂ}
  {t x T α β : W → ℝ}

/-- On the set `U` the function `G` is the product of `F` with the square of a continuous function
without zeros. -/
def IsSquareTimes (U : Set W) (F G : W → ℂ) : Prop :=
  ∃ r : W → ℂ, ContinuousOn r U ∧ ∀ w ∈ U, r w ≠ 0 ∧ G w = r w ^ 2 * F w

namespace IsSquareTimes

theorem trans (h : IsSquareTimes U F G) (h' : IsSquareTimes U G K) : IsSquareTimes U F K := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  refine ⟨fun w => s w * r w, hs.mul hr, fun w hw => ⟨mul_ne_zero (h' w hw).1 (h w hw).1, ?_⟩⟩
  rw [(h' w hw).2, (h w hw).2, mul_pow, mul_assoc]

theorem symm (h : IsSquareTimes U F G) : IsSquareTimes U G F := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨fun w => (r w)⁻¹, hr.inv₀ fun w hw => (h w hw).1, fun w hw =>
    ⟨inv_ne_zero (h w hw).1, ?_⟩⟩
  rw [(h w hw).2, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (h w hw).1, one_pow, one_mul]

theorem mul (h : IsSquareTimes U F G) (h' : IsSquareTimes U F' G') :
    IsSquareTimes U (fun w => F w * F' w) fun w => G w * G' w := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  refine ⟨fun w => r w * s w, hr.mul hs, fun w hw => ⟨mul_ne_zero (h w hw).1 (h' w hw).1, ?_⟩⟩
  show G w * G' w = (r w * s w) ^ 2 * (F w * F' w)
  rw [(h w hw).2, (h' w hw).2, mul_pow, mul_mul_mul_comm]

/-- Constant multiples. -/
theorem const_mul (U : Set W) (F : W → ℂ) {c : ℂ} (hc : c ≠ 0) :
    IsSquareTimes U F fun w => c * F w := by
  refine ⟨fun _ => Complex.exp (Complex.log c / 2), continuousOn_const, fun w _ =>
    ⟨Complex.exp_ne_zero _, ?_⟩⟩
  rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, Complex.exp_log hc]

/-- The ends of a homotopy without zeros. -/
theorem of_homotopy {K : ℝ × W → ℂ} (hK : ContinuousOn K (Icc 0 1 ×ˢ U))
    (hK0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ U, K (t, w) ≠ 0) :
    IsSquareTimes U (fun w => K (0, w)) fun w => K (1, w) := by
  obtain ⟨r, hr, h⟩ := exists_continuous_sq_mul_eq (W := U) (K := fun p => K (p.1, p.2))
    (hK.comp (by fun_prop) fun p hp => ⟨hp.1, p.2.2⟩) fun t ht w => hK0 t ht w w.2
  have h1 : ∀ w : U, Function.extend Subtype.val r 0 (w : W) = r w :=
    fun w => Subtype.val_injective.extend_apply _ _ w
  refine ⟨Function.extend Subtype.val r 0,
    continuousOn_iff_continuous_domRestrict.2 (hr.congr fun w => (h1 w).symm), fun w hw => ?_⟩
  have h2 : Function.extend Subtype.val r 0 w ^ 2 * K (0, w) = K (1, w) :=
    (congrArg (· ^ 2 * K (0, w)) (h1 ⟨w, hw⟩)).trans (h ⟨w, hw⟩)
  exact ⟨fun h3 => hK0 1 (right_mem_Icc.2 zero_le_one) w hw (by rw [← h2, h3]; ring), h2.symm⟩

/-- Functions whose values are never on opposite rays. -/
theorem of_slitPlane (hF : ContinuousOn F U) (hG : ContinuousOn G U)
    (h : ∀ w ∈ U, G w / F w ∈ Complex.slitPlane) : IsSquareTimes U F G := by
  have h0 : ∀ w ∈ U, F w ≠ 0 := fun w hw h0 => Complex.slitPlane_ne_zero (h w hw) (by simp [h0])
  refine ⟨fun w => Complex.exp (Complex.log (G w / F w) / 2), ((hG.div hF h0).clog h
    |>.div_const 2).cexp, fun w hw => ⟨Complex.exp_ne_zero _, ?_⟩⟩
  rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
    Complex.exp_log (Complex.slitPlane_ne_zero (h w hw)), div_mul_cancel₀ _ (h0 w hw)]

/-- Functions whose values are on the same side of the real line, or on the same ray of it. -/
theorem of_im (hF : ContinuousOn F U) (hG : ContinuousOn G U) (h : ∀ w ∈ U,
    0 < (F w).im * (G w).im ∨ (F w).im = 0 ∧ (G w).im = 0 ∧ 0 < (F w).re * (G w).re) :
    IsSquareTimes U F G := by
  refine of_slitPlane hF hG fun w hw => ?_
  have h0 : 0 < Complex.normSq (F w) := Complex.normSq_pos.2 fun h0 => by simpa [h0] using h w hw
  rw [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, ← add_div, ← sub_div,
    div_pos_iff_of_pos_right h0, div_ne_zero_iff, and_iff_left h0.ne']
  rcases h w hw with h1 | ⟨h1, h2, h3⟩
  · by_contra! h2
    have h3 : ((G w).re * (F w).re) * ((F w).im * (G w).im) = ((G w).re * (F w).im) ^ 2 := by
      linear_combination (G w).re * (F w).im * h2.2
    nlinarith [sq_nonneg ((G w).re * (F w).im)]
  · left
    rw [h1, h2]
    linarith

end IsSquareTimes

/-- **Functions which vanish along a fibre** of a map to the circle with the angle `β`. -/
theorem isSquareTimes_hole (T : W → ℝ) (hβ : ContinuousOn β U) :
    IsSquareTimes U (fun w => (⟨T w * Real.cos (β w / 2), Real.sin (β w / 2)⟩ : ℂ))
      fun w => (1 - T w) - (1 + T w) * Complex.exp (β w * Complex.I) := by
  refine (IsSquareTimes.const_mul U _ (c := -2) (by norm_num)).trans
    ⟨fun w => Complex.exp (β w / 4 * Complex.I), by fun_prop,
      fun w _ => ⟨Complex.exp_ne_zero _, ?_⟩⟩
  have h1 : Complex.exp (β w / 4 * Complex.I) ^ 2 =
      Real.cos (β w / 2) + Real.sin (β w / 2) * Complex.I := by
    rw [← Complex.exp_nat_mul, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    congr 1
    push_cast
    ring
  have h2 : Complex.exp (β w * Complex.I) =
      (Real.cos (β w / 2) + Real.sin (β w / 2) * Complex.I) ^ 2 := by
    rw [← h1, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h3 : (Real.cos (β w / 2) ^ 2 + Real.sin (β w / 2) ^ 2 : ℂ) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (β w / 2)
  show (1 - T w) - (1 + T w) * Complex.exp (β w * Complex.I) =
    Complex.exp (β w / 4 * Complex.I) ^ 2 * (-2 * ⟨T w * Real.cos (β w / 2), Real.sin (β w / 2)⟩)
  rw [h1, h2, Complex.mk_eq_add_mul_I, Complex.ofReal_mul]
  linear_combination (T w - 1 : ℂ) * h3 + (1 - T w) * Real.sin (β w / 2) ^ 2 * Complex.I_sq

/-- **A hole along one line.**  If the angle `β` changes its sign with `x`, and the time `T` does so
with `t` where `x` vanishes, then the hole is like the complex function `t + i x`. -/
theorem isSquareTimes_line (ht : ContinuousOn t U) (hx : ContinuousOn x U) (hT : ContinuousOn T U)
    (hβ : ContinuousOn β U) (hβπ : ∀ w ∈ U, |β w| < 2 * Real.pi)
    (h : ∀ w ∈ U, 0 < x w * β w ∨ x w = 0 ∧ β w = 0 ∧ 0 < t w * T w) :
    IsSquareTimes U (fun w => (⟨t w, x w⟩ : ℂ))
      fun w => (1 - T w) - (1 + T w) * Complex.exp (β w * Complex.I) := by
  have hc : ∀ {f g : W → ℝ}, ContinuousOn f U → ContinuousOn g U →
      ContinuousOn (fun w => (⟨f w, g w⟩ : ℂ)) U := fun hf hg =>
    Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (hf.prodMk hg)
  refine (IsSquareTimes.of_im (hc ht hx) (hc (hT.mul (by fun_prop)) (by fun_prop)) fun w hw =>
    ?_).trans (isSquareTimes_hole T hβ)
  obtain ⟨h1, h2⟩ := abs_lt.1 (hβπ w hw)
  rcases h w hw with h3 | ⟨h3, h4, h5⟩
  · left
    show 0 < x w * Real.sin (β w / 2)
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact mul_pos h4 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    · exact mul_pos_of_neg_of_neg h4 (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
  · right
    refine ⟨h3, ?_, ?_⟩
    · simp [h4]
    · simpa [h4] using h5

/-- **A hole along two lines**, where the angle is `0` and `2 π`. -/
theorem isSquareTimes_two_lines (ht : ContinuousOn t U) (hx : ContinuousOn x U)
    (hxπ : ∀ w ∈ U, x w ∈ Ioo (-Real.pi) (3 * Real.pi))
    (h : ∀ w ∈ U, t w = 0 → x w ≠ 0 ∧ x w ≠ 2 * Real.pi) :
    IsSquareTimes U (fun w => (1 - t w) - (1 + t w) * Complex.exp (x w * Complex.I))
      fun w => (⟨t w, x w⟩ * ⟨t w, x w - 2 * Real.pi⟩ : ℂ) := by
  have hc : ∀ {f g : W → ℝ}, ContinuousOn f U → ContinuousOn g U →
      ContinuousOn (fun w => (⟨f w, g w⟩ : ℂ)) U := fun hf hg =>
    Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (hf.prodMk hg)
  refine (isSquareTimes_hole t hx).symm.trans ((IsSquareTimes.const_mul U _ (c := -Complex.I)
    (neg_ne_zero.2 Complex.I_ne_zero)).trans (IsSquareTimes.of_im (continuousOn_const.mul
      (hc (ht.mul (by fun_prop)) (by fun_prop)))
      ((hc ht hx).mul (hc ht (hx.sub continuousOn_const))) fun w hw => ?_))
  obtain ⟨h1, h2⟩ := hxπ w hw
  have h3 := h w hw
  have h4 : (-Complex.I * ⟨t w * Real.cos (x w / 2), Real.sin (x w / 2)⟩).im =
      -(t w * Real.cos (x w / 2)) := by simp
  have h5 : (-Complex.I * ⟨t w * Real.cos (x w / 2), Real.sin (x w / 2)⟩).re =
      Real.sin (x w / 2) := by simp
  have h6 : (⟨t w, x w⟩ * ⟨t w, x w - 2 * Real.pi⟩ : ℂ).im = 2 * t w * (x w - Real.pi) := by
    rw [Complex.mul_im]
    ring
  have h7 : (⟨t w, x w⟩ * ⟨t w, x w - 2 * Real.pi⟩ : ℂ).re =
      t w ^ 2 + x w * (2 * Real.pi - x w) := by
    rw [Complex.mul_re]
    ring
  rw [h4, h5, h6, h7]
  have hπ := Real.pi_pos
  rcases eq_or_ne (t w) 0 with h8 | h8
  · right
    rw [h8]
    refine ⟨by simp, by simp, ?_⟩
    rw [sq, zero_mul, zero_add]
    rcases lt_trichotomy (x w) 0 with h9 | h9 | h9
    · exact mul_pos_of_neg_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
        (mul_neg_of_neg_of_pos h9 (by linarith))
    · exact absurd h9 (h3 h8).1
    · rcases lt_or_gt_of_ne (h3 h8).2 with h10 | h10
      · exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
          (mul_pos h9 (by linarith))
      · refine mul_pos_of_neg_of_neg ?_ (mul_neg_of_pos_of_neg h9 (by linarith))
        have := Real.sin_pos_of_pos_of_lt_pi (x := x w / 2 - Real.pi) (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at this
        linarith
  · have h9 : 0 < t w ^ 2 := by positivity
    rcases lt_trichotomy (x w) Real.pi with h10 | h10 | h10
    · left
      have := Real.cos_pos_of_mem_Ioo (x := x w / 2) ⟨by linarith, by linarith⟩
      nlinarith [mul_pos (mul_pos h9 this) (sub_pos.2 h10)]
    · right
      rw [h10, Real.cos_pi_div_two, Real.sin_pi_div_two]
      exact ⟨by simp, by simp, by nlinarith [mul_pos hπ hπ]⟩
    · left
      have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := x w / 2) (by linarith) (by linarith)
      nlinarith [mul_pos (mul_pos h9 (neg_pos.2 this)) (sub_pos.2 h10)]

/-- A hole at a later time. -/
theorem isSquareTimes_one_later {z : W → ℂ} (hT : ContinuousOn T U) (hz : ContinuousOn z U)
    (hz1 : ∀ w ∈ U, ‖z w‖ = 1) (h : ∀ w ∈ U, T w < 0) :
    IsSquareTimes U (fun _ => 1) fun w => (1 - T w) - (1 + T w) * z w := by
  have hTc : ContinuousOn (fun w => (T w : ℂ)) U := Complex.continuous_ofReal.comp_continuousOn hT
  refine .of_slitPlane continuousOn_const ((continuousOn_const.sub hTc).sub
    ((continuousOn_const.add hTc).mul hz)) fun w hw => ?_
  rw [div_one, Complex.mem_slitPlane_iff]
  left
  have h1 : |(z w).re| ≤ 1 := (hz1 w hw) ▸ Complex.abs_re_le_norm (z w)
  have h2 : ((1 - T w : ℂ) - (1 + T w) * z w).re = 1 - T w - (1 + T w) * (z w).re := by
    simp
  rw [h2]
  obtain ⟨h3, h4⟩ := abs_le.1 h1
  rcases h4.lt_or_eq with h4 | h4
  · nlinarith [mul_nonneg (neg_pos.2 (h w hw)).le (neg_le_iff_add_nonneg'.1 h3)]
  · rw [h4]
    linarith [h w hw]

/-- **The holes of the cut cylinder** become three holes at different times, with a further one at
a later time. -/
theorem isSquareTimes_cutHoles {δ τ₀ τ₁ τ₂ t₀ t₁ t₂ t₃ : ℝ} {z : W → ℂ} (hδ : 0 < δ)
    (hδπ : 3 * δ < Real.pi) (ht : ContinuousOn t U) (hx : ContinuousOn x U) (hT : ContinuousOn T U)
    (hα : ContinuousOn α U) (hz : ContinuousOn z U) (hz1 : ∀ w ∈ U, ‖z w‖ = 1)
    (hT3 : ∀ w ∈ U, T w < t₃) (hxδ : ∀ w ∈ U, x w ∈ Ioo (-(3 * δ)) (2 * Real.pi - δ))
    (h0 : ∀ w ∈ U, t w = 0 → x w ≠ -(2 * δ) ∧ x w ≠ 0 ∧ x w ≠ 2 * Real.pi - 2 * δ)
    (hα₀ : ∀ w ∈ U, 0 < (x w + 2 * δ) * (α w - τ₀) ∨
      x w + 2 * δ = 0 ∧ α w - τ₀ = 0 ∧ (t w ≠ 0 → 0 < t w * (T w - t₀)))
    (hα₁ : ∀ w ∈ U, 0 < x w * (α w - τ₁) ∨
      x w = 0 ∧ α w - τ₁ = 0 ∧ (t w ≠ 0 → 0 < t w * (T w - t₁)))
    (hα₂ : ∀ w ∈ U, 0 < (x w + 2 * δ - 2 * Real.pi) * (α w - τ₂) ∨
      x w + 2 * δ - 2 * Real.pi = 0 ∧ α w - τ₂ = 0 ∧ (t w ≠ 0 → 0 < t w * (T w - t₂)))
    (hπ : ∀ w ∈ U, |α w - τ₀| < 2 * Real.pi ∧ |α w - τ₁| < 2 * Real.pi ∧
      |α w - τ₂| < 2 * Real.pi) :
    IsSquareTimes U (fun w => ((1 - t w) - (1 + t w) * Complex.exp (x w * Complex.I)) *
      ((1 - t w) - (1 + t w) * Complex.exp ((x w + 2 * δ : ℝ) * Complex.I)))
      fun w =>
        ((1 - (T w - t₀ : ℝ)) - (1 + (T w - t₀ : ℝ)) * Complex.exp ((α w - τ₀ : ℝ) * Complex.I)) *
        (((1 - (T w - t₁ : ℝ)) - (1 + (T w - t₁ : ℝ)) * Complex.exp ((α w - τ₁ : ℝ) * Complex.I)) *
        (((1 - (T w - t₂ : ℝ)) - (1 + (T w - t₂ : ℝ)) * Complex.exp ((α w - τ₂ : ℝ) * Complex.I)) *
        ((1 - (T w - t₃ : ℝ)) - (1 + (T w - t₃ : ℝ)) * z w))) := by
  have hline : ∀ {x' : W → ℝ} {τ s : ℝ}, ContinuousOn x' U → (∀ w ∈ U, t w = 0 → x' w ≠ 0) →
      (∀ w ∈ U, 0 < x' w * (α w - τ) ∨
        x' w = 0 ∧ α w - τ = 0 ∧ (t w ≠ 0 → 0 < t w * (T w - s))) →
      (∀ w ∈ U, |α w - τ| < 2 * Real.pi) → IsSquareTimes U (fun w => (⟨t w, x' w⟩ : ℂ))
        fun w => (1 - (T w - s : ℝ)) - (1 + (T w - s : ℝ)) *
          Complex.exp ((α w - τ : ℝ) * Complex.I) := fun hx' h1 h2 h3 =>
    isSquareTimes_line ht hx' (hT.sub continuousOn_const) (hα.sub continuousOn_const) h3
      fun w hw => (h2 w hw).imp_right fun h => ⟨h.1, h.2.1, h.2.2 fun h4 => h1 w hw h4 h.1⟩
  have h1 : IsSquareTimes U (fun w => (1 - t w) - (1 + t w) * Complex.exp (x w * Complex.I))
      fun w => (⟨t w, x w⟩ : ℂ) := by
    refine (isSquareTimes_line ht hx ht hx (fun w hw => abs_lt.2 ⟨?_, ?_⟩) fun w hw => ?_).symm
    · linarith [(hxδ w hw).1]
    · linarith [(hxδ w hw).2]
    · rcases eq_or_ne (x w) 0 with h1 | h1
      · exact Or.inr ⟨h1, h1, mul_self_pos.2 fun h2 => (h0 w hw h2).2.1 h1⟩
      · exact Or.inl (mul_self_pos.2 h1)
  have hx₀ : ContinuousOn (fun w => x w + 2 * δ) U := hx.add continuousOn_const
  have hx₂ : ContinuousOn (fun w => x w + 2 * δ - 2 * Real.pi) U := hx₀.sub continuousOn_const
  have hT₃ : ContinuousOn (fun w => T w - t₃) U := hT.sub continuousOn_const
  have h2 := isSquareTimes_two_lines ht hx₀ (fun w hw => ⟨by linarith [(hxδ w hw).1],
    by linarith [(hxδ w hw).2]⟩) fun w hw h2 => ⟨fun h3 => (h0 w hw h2).1 (by linarith),
      fun h3 => (h0 w hw h2).2.2 (by linarith)⟩
  obtain ⟨r, hr, h⟩ := ((h1.trans (hline hx (fun w hw h2 => (h0 w hw h2).2.1) hα₁
    fun w hw => (hπ w hw).2.1)).mul (h2.trans ((hline hx₀
      (fun w hw h2 h3 => (h0 w hw h2).1 (by linarith)) hα₀ fun w hw => (hπ w hw).1).mul
      (hline hx₂ (fun w hw h2 h3 => (h0 w hw h2).2.2 (by linarith)) hα₂
        fun w hw => (hπ w hw).2.2)))).mul
      (isSquareTimes_one_later hT₃ hz hz1 fun w hw => sub_neg.2 (hT3 w hw))
  refine ⟨r, hr, fun w hw => ⟨(h w hw).1, ?_⟩⟩
  have h3 := (h w hw).2
  simp only [mul_one] at h3
  rw [← h3]
  ring

end FurtherProofs.PropertyP
