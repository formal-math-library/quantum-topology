/-
Fields of directions over the plane with a given winding number.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PlaneDirection
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Model fields of directions

For every natural number `n` there is a field of directions over the plane with the winding number
`n` along the unit circle, which is the first coordinate vector at `n` points, the roots of an
equation `z ^ n = c`. Composed with the conjugation it has the winding number `-n`.

## Main results

* `FurtherProofs.KuperbergFramed.modelField`: the field.
* `FurtherProofs.KuperbergFramed.isDiscField_modelField`: it is a field of the class.
-/

open Set Filter Module Manifold Manifold3.KKT TranslationFilling
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The constant of the equation. -/
def modelConst (n : ℕ) : ℝ := (1 / 2) ^ (n + 1)

/-- A cutoff which is one up to the radius `3 / 4` and zero from the radius one on. -/
def modelCut (r : ℝ) : ℝ := max 0 (min 1 (4 - 4 * r))

/-- The coordinate of the field inside the unit disc. -/
def modelInner (n : ℕ) (z : ℂ) : ℂ := z ^ n - (modelConst n * modelCut ‖z‖ : ℝ)

open Classical in
/-- The field of directions; `τ` is the identity or the conjugation of the plane. -/
def modelField (n : ℕ) (τ : ℂ →L[ℝ] ℂ) (z : ℂ) : VecThree :=
  if ‖z‖ ≤ 1 then hopfDir 1 (τ (modelInner n z))
  else hopfDir (conj ((tent ‖z‖ : ℂ) * τ (z ^ n))) 1

variable {n : ℕ} {τ : ℂ →L[ℝ] ℂ} {z : ℂ}

/-- On the unit circle the coordinate is the power. -/
theorem modelInner_of_norm_eq_one (hz : ‖z‖ = 1) : modelInner n z = z ^ n := by
  simp [modelInner, modelCut, hz]

/-- The field on the unit circle. -/
theorem modelField_of_norm_eq_one (hτ : ∀ z, ‖τ z‖ = ‖z‖) (hz : ‖z‖ = 1) :
    modelField n τ z = hopfDir (conj ((tent ‖z‖ : ℂ) * τ (z ^ n))) 1 := by
  have h1 : ‖τ (z ^ n)‖ = 1 := by rw [hτ, norm_pow, hz, one_pow]
  have h2 : τ (z ^ n) ≠ 0 := norm_ne_zero_iff.1 (h1.trans_ne one_ne_zero)
  have h3 : τ (z ^ n) * conj (τ (z ^ n)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
    simp
  rw [modelField, if_pos hz.le, modelInner_of_norm_eq_one hz, ← hopfDir_mul h2 (conj _), mul_one]
  simp [hz, tent, h3]

/-- The direction does not reach the opposite of the first coordinate vector. -/
theorem hopfDir_one_ne (p : ℂ) : hopfDir 1 p 0 ≠ -1 := by
  have h1 := Complex.normSq_nonneg p
  have h2 : 1 + Complex.normSq p ≠ 0 := by linarith
  simp only [hopfDir, PiLp.smul_apply]
  simp
  rw [inv_mul_eq_div, div_eq_iff h2]
  intro h
  linarith

/-- The direction does not reach the first coordinate vector. -/
theorem hopfDir_ne_one (c : ℂ) : hopfDir c 1 0 ≠ 1 := by
  have h1 := Complex.normSq_nonneg c
  have h2 : Complex.normSq c + 1 ≠ 0 := by linarith
  simp only [hopfDir, PiLp.smul_apply]
  simp
  rw [inv_mul_eq_div, div_eq_iff h2]
  intro h
  linarith

/-- **The model field is a field of directions of the class.** -/
theorem isDiscField_modelField (hτ : ∀ z, ‖τ z‖ = ‖z‖) : IsDiscField (modelField n τ) 2 := by
  constructor
  · have h1 : Continuous (modelInner n) := by
      unfold modelInner modelCut
      fun_prop
    refine continuous_if_le continuous_norm continuous_const ?_ ?_ fun z hz => ?_
    · exact continuousOn_hopfDir continuousOn_const (τ.continuous.comp h1).continuousOn
        fun q hq => Or.inl one_ne_zero
    · refine continuousOn_hopfDir (Continuous.continuousOn ?_) continuousOn_const
        fun q hq => Or.inr one_ne_zero
      exact Complex.continuous_conj.comp ((Complex.continuous_ofReal.comp
        (continuous_tent.comp continuous_norm)).mul (τ.continuous.comp (continuous_pow n)))
    · have h2 := modelField_of_norm_eq_one (n := n) hτ hz
      rwa [modelField, if_pos hz.le] at h2
  · intro z
    unfold modelField
    split_ifs
    exacts [norm_hopfDir (Or.inl one_ne_zero), norm_hopfDir (Or.inr one_ne_zero)]
  · intro z hz
    rw [modelField, if_pos hz]
    exact hopfDir_one_ne _
  · intro z hz
    rcases hz.eq_or_lt with h | h
    · rw [modelField_of_norm_eq_one hτ h.symm]
      exact hopfDir_ne_one _
    · rw [modelField, if_neg h.not_ge]
      exact hopfDir_ne_one _
  · intro z hz
    have h3 : tent ‖z‖ = 0 := by
      rw [tent, max_eq_left]
      rw [abs_of_nonneg (by linarith)]
      linarith
    rw [modelField, if_neg (by linarith), h3]
    simp [hopfDir_zero]

end FurtherProofs.KuperbergFramed

end
