/-
Changes of the angle that move two given angles to opposite ones.
-/
import Canon.Lemmas.Analysis.MorseModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Changes of the angle

The angle map of an automorphism of the disc fixing `1` and `-1` is a change of angle that takes
two opposite angles to any two given ones.

## Main results

* `FloerTheory.BorderedUniqueness.Cap.exists_angleChange`: the change of angle.
-/

open scoped ContDiff Real
open Set

noncomputable section

namespace FloerTheory.BorderedUniqueness.Cap

/-- **A change of angle through two given angles.**  For two angles less than a turn apart some
increasing smooth map of the line that commutes with the turn takes `0` to the first and `π` to
the second. -/
theorem exists_angleChange {θ₀ θ₁ : ℝ} (h : θ₁ - θ₀ ∈ Ioo 0 (2 * π)) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ s, 0 < deriv φ s) ∧ (∀ s, φ (s + 2 * π) = φ s + 2 * π) ∧
      φ 0 = θ₀ ∧ φ π = θ₁ := by
  set a : ℝ := Real.tan ((π - (θ₁ - θ₀)) / 4)
  have hπ := Real.pi_pos
  have hI : (π - (θ₁ - θ₀)) / 4 ∈ Ioo (-(π / 4)) (π / 4) :=
    ⟨by linarith [h.2], by linarith [h.1]⟩
  have hI2 : (π - (θ₁ - θ₀)) / 4 ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [hI.1], by linarith [hI.2]⟩
  have hmono := Real.strictMonoOn_tan
  have ha : |a| < 1 := by
    rw [abs_lt]
    constructor
    · have := hmono ⟨by linarith, by linarith⟩ hI2 hI.1
      rwa [Real.tan_neg, Real.tan_pi_div_four] at this
    · have := hmono hI2 ⟨by linarith, by linarith⟩ hI.2
      rwa [Real.tan_pi_div_four] at this
  have hpos : ∀ s : ℝ, 0 < 1 + a * Real.cos s := fun s => by
    nlinarith [abs_lt.1 ha, Real.abs_cos_le_one s, abs_mul a (Real.cos s),
      neg_abs_le (a * Real.cos s), mul_le_mul_of_nonneg_left (Real.abs_cos_le_one s) (abs_nonneg a)]
  set g : ℝ → ℝ := fun s => s - 2 * Real.arctan (a * Real.sin s / (1 + a * Real.cos s))
  have hg : ContDiff ℝ ∞ g := contDiff_id.sub (contDiff_const.mul
    (Real.contDiff_arctan.comp ((contDiff_const.mul Real.contDiff_sin).div
      (contDiff_const.add (contDiff_const.mul Real.contDiff_cos)) fun s => (hpos s).ne')))
  have hd : ∀ s, HasDerivAt g
      ((1 - a ^ 2) / (1 + 2 * a * Real.cos s + a ^ 2)) s := fun s => by
    have h1 : HasDerivAt (fun s => a * Real.sin s / (1 + a * Real.cos s))
        ((a * Real.cos s * (1 + a * Real.cos s) - a * Real.sin s * (a * -Real.sin s)) /
          (1 + a * Real.cos s) ^ 2) s :=
      ((Real.hasDerivAt_sin s).const_mul a).div (((Real.hasDerivAt_cos s).const_mul a).const_add 1)
        (hpos s).ne'
    refine ((hasDerivAt_id s).sub ((h1.arctan).const_mul 2)).congr_deriv ?_
    have h2 : 1 + 2 * a * Real.cos s + a ^ 2 =
        (1 + a * Real.cos s) ^ 2 + (a * Real.sin s) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq s]
    have h3 := hpos s
    have h4 : 0 < (1 + a * Real.cos s) ^ 2 + (a * Real.sin s) ^ 2 := by positivity
    rw [h2]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq s]
  have hgpos : ∀ s, 0 < deriv g s := fun s => by
    rw [(hd s).deriv]
    have h2 : 1 + 2 * a * Real.cos s + a ^ 2 =
        (1 + a * Real.cos s) ^ 2 + (a * Real.sin s) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq s]
    rw [h2]
    have := hpos s
    exact div_pos (by nlinarith [abs_lt.1 ha]) (by positivity)
  have hper : ∀ s, g (s + 2 * π) = g s + 2 * π := fun s => by
    simp only [g, Real.sin_add_two_pi, Real.cos_add_two_pi]
    ring
  refine ⟨fun s => θ₀ + (g (s - π / 2) - g (-(π / 2))), ?_, fun s => ?_, fun s => ?_, by simp, ?_⟩
  · exact contDiff_const.add ((hg.comp (contDiff_id.sub contDiff_const)).sub contDiff_const)
  · have h1 : HasDerivAt (fun s => θ₀ + (g (s - π / 2) - g (-(π / 2)))) (deriv g (s - π / 2)) s :=
      (((hg.differentiable (by simp) (s - π / 2)).hasDerivAt.comp_sub_const s (π / 2)).sub_const
        _).const_add θ₀
    rw [h1.deriv]
    exact hgpos _
  · simp only [show s + 2 * π - π / 2 = s - π / 2 + 2 * π by ring, hper]
    ring
  · simp only [show π - π / 2 = π / 2 by ring, g, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two,
      Real.cos_pi_div_two, mul_zero, add_zero, div_one, mul_one, mul_neg, Real.arctan_neg, a,
      Real.arctan_tan hI2.1 hI2.2]
    ring

end FloerTheory.BorderedUniqueness.Cap

end
