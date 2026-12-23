/-
Holomorphic maps of the unit disc to the upper half plane.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic

/-!
# The half plane as a disc

A Möbius map takes the open unit disc to the upper half plane and its centre to any given point.
Points near the unit circle leave every compact part of the half plane.

## Main definitions

* `KnotContact.toHalf w₀`: the Möbius map with centre `w₀`.

## Main results

* `KnotContact.injOn_toHalf`: it is injective.
* `KnotContact.exists_toHalf_notMem`: it leaves compact sets.
-/

open Metric Set
open scoped ComplexConjugate

noncomputable section

namespace KnotContact

variable {w₀ ζ w : ℂ}

/-- The holomorphic map of the unit disc to the upper half plane that takes the centre to `w₀`. -/
def toHalf (w₀ ζ : ℂ) : ℂ :=
  (w₀ - conj w₀ * ζ) / (1 - ζ)

theorem toHalf_zero (w₀ : ℂ) : toHalf w₀ 0 = w₀ := by
  simp [toHalf]

private theorem one_sub_ne_zero (hζ : ‖ζ‖ < 1) : 1 - ζ ≠ 0 := fun h => by
  simp [← sub_eq_zero.1 h] at hζ

theorem differentiableOn_toHalf (w₀ : ℂ) : DifferentiableOn ℂ (toHalf w₀) (ball 0 1) := by
  refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun ζ hζ => ?_
  exact one_sub_ne_zero (mem_ball_zero_iff.1 hζ)

theorem toHalf_im_pos (h₀ : 0 < w₀.im) (hζ : ‖ζ‖ < 1) : 0 < (toHalf w₀ ζ).im := by
  have h1 : 0 < Complex.normSq (1 - ζ) := Complex.normSq_pos.2 (one_sub_ne_zero hζ)
  have h2 : Complex.normSq ζ < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_lt_one₀ (norm_nonneg _) hζ two_ne_zero
  have h3 : (toHalf w₀ ζ).im = w₀.im * (1 - Complex.normSq ζ) / Complex.normSq (1 - ζ) := by
    rw [toHalf, Complex.div_im, ← sub_div]
    congr 1
    simp [Complex.normSq_apply]
    ring
  rw [h3]
  exact div_pos (mul_pos h₀ (sub_pos.2 h2)) h1

/-- The inverse map. -/
theorem toHalf_sub_div (h₀ : 0 < w₀.im) (hζ : ‖ζ‖ < 1) :
    (toHalf w₀ ζ - w₀) / (toHalf w₀ ζ - conj w₀) = ζ := by
  have h1 := one_sub_ne_zero hζ
  have h2 : w₀ - conj w₀ ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have h3 : toHalf w₀ ζ - w₀ = ζ * (w₀ - conj w₀) / (1 - ζ) := by
    rw [toHalf]
    field_simp
    ring
  have h4 : toHalf w₀ ζ - conj w₀ = (w₀ - conj w₀) / (1 - ζ) := by
    rw [toHalf]
    field_simp
    ring
  rw [h3, h4]
  field_simp

theorem injOn_toHalf (h₀ : 0 < w₀.im) : InjOn (toHalf w₀) (ball 0 1) := fun ζ hζ ξ hξ h => by
  rw [← toHalf_sub_div h₀ (mem_ball_zero_iff.1 hζ), h, toHalf_sub_div h₀ (mem_ball_zero_iff.1 hξ)]

private theorem sub_conj_ne_zero (h₀ : 0 < w₀.im) (hw : 0 < w.im) : w - conj w₀ ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this
  linarith

theorem norm_sub_div_lt_one (h₀ : 0 < w₀.im) (hw : 0 < w.im) :
    ‖(w - w₀) / (w - conj w₀)‖ < 1 := by
  have h1 : 0 < ‖w - conj w₀‖ := norm_pos_iff.2 (sub_conj_ne_zero h₀ hw)
  rw [norm_div, div_lt_one h1]
  refine lt_of_pow_lt_pow_left₀ 2 h1.le ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp
  nlinarith [mul_pos h₀ hw]

/-- **Near the unit circle the map leaves a compact part** of the half plane. -/
theorem exists_toHalf_notMem (h₀ : 0 < w₀.im) {A : Set ℂ} (hA : IsCompact A)
    (hA0 : ∀ w ∈ A, 0 < w.im) : ∃ R ∈ Ioo (0 : ℝ) 1, ∀ ζ, ‖ζ‖ = R → toHalf w₀ ζ ∉ A := by
  have hc : ContinuousOn (fun w => 1 - ‖(w - w₀) / (w - conj w₀)‖) A :=
    continuousOn_const.sub (ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw =>
      sub_conj_ne_zero h₀ (hA0 w hw)).norm
  obtain ⟨r, hr, h⟩ := hA.exists_forall_le' hc fun w hw =>
    sub_pos.2 (norm_sub_div_lt_one h₀ (hA0 w hw))
  obtain ⟨R, h1, h2⟩ := exists_between (max_lt (sub_lt_self 1 hr) one_pos)
  refine ⟨R, ⟨(le_max_right _ _).trans_lt h1, h2⟩, fun ζ hζ hA => ?_⟩
  have h3 := h _ hA
  rw [toHalf_sub_div h₀ (hζ.trans_lt h2), hζ] at h3
  linarith [(le_max_left (1 - r) 0).trans_lt h1]

end KnotContact
