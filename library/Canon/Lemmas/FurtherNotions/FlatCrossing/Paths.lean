/-
Moving finitely many points of the punctured disc to the positive half-axis.
-/
import Canon.Lemmas.FurtherNotions.FlatCrossing.Tubes
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Paths in the punctured disc

Different points of the punctured disc, in the order of their radii, are moved to given points of
the positive half-axis, in the same order, without meeting: the angles and the radii are changed
linearly.

## Main results

* `FurtherNotions.FlatCrossing.exists_paths`
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace FurtherNotions.FlatCrossing

/-- **Paths in the punctured disc** from given points to points of the half-axis, different at all
times. -/
theorem exists_paths {N : ℕ} {v : Fin N → ℂ} (hv : Injective v) (hv0 : ∀ k, v k ∈ annulus)
    (hmono : Monotone fun k => ‖v k‖) {x : Fin N → ℝ} (hx : StrictMono x)
    (hx0 : ∀ k, x k ∈ Ioo (0 : ℝ) 1) :
    ∃ γ : Fin N → ℝ → ℂ, (∀ k, ContDiff ℝ ∞ (γ k)) ∧ (∀ k, γ k 0 = v k) ∧ (∀ k, γ k 1 = x k) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, (∀ k, γ k r ∈ annulus) ∧ Injective fun k => γ k r := by
  let ρ : Fin N → ℝ → ℝ := fun k r => (1 - r) * ‖v k‖ + r * x k
  let γ : Fin N → ℝ → ℂ := fun k r =>
    (ρ k r : ℂ) * Complex.exp (((1 - r) * (v k).arg : ℝ) * Complex.I)
  have h0 : ∀ k, γ k 0 = v k := fun k => by
    simp only [γ, ρ, sub_zero, one_mul, zero_mul, add_zero]
    exact Complex.norm_mul_exp_arg_mul_I (v k)
  have hρ : ∀ r ∈ Icc (0 : ℝ) 1, ∀ k, ρ k r ∈ Ioo (0 : ℝ) 1 := fun r hr k =>
    (convex_Ioo (0 : ℝ) 1) (hv0 k) (hx0 k) (sub_nonneg.2 hr.2) hr.1 (by ring)
  have hnorm : ∀ r ∈ Icc (0 : ℝ) 1, ∀ k, ‖γ k r‖ = ρ k r := fun r hr k => by
    simp only [γ]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hρ r hr k).1.le]
  refine ⟨γ, fun k => ?_, h0, fun k => by simp [γ, ρ], fun r hr => ⟨fun k => ?_, ?_⟩⟩
  · have h1 : ContDiff ℝ ∞ fun r : ℝ => (1 - r) * ‖v k‖ + r * x k := by fun_prop
    have h2 : ContDiff ℝ ∞ fun r : ℝ => (1 - r) * (v k).arg := by fun_prop
    exact (Complex.ofRealCLM.contDiff.comp h1).mul
      ((Complex.ofRealCLM.contDiff.comp h2).mul contDiff_const).cexp
  · rw [annulus, mem_ofPred_eq, hnorm r hr k]
    exact hρ r hr k
  · have key : ∀ k l, k < l → γ k r ≠ γ l r := fun k l hkl h => by
      rcases hr.1.eq_or_lt with h' | h'
      · rw [← h', h0, h0] at h
        exact hkl.ne (hv h)
      · have h1 := congrArg norm h
        rw [hnorm r hr, hnorm r hr] at h1
        have h2 := mul_le_mul_of_nonneg_left (hmono hkl.le) (sub_nonneg.2 hr.2)
        have h3 := mul_lt_mul_of_pos_left (hx hkl) h'
        simp only [ρ] at h1 h2
        linarith
    intro k l h
    rcases lt_trichotomy k l with h' | h' | h'
    · exact absurd h (key k l h')
    · exact h'
    · exact absurd h.symm (key l k h')

end FurtherNotions.FlatCrossing
