/-
Directions moved to the first coordinate vector or to its opposite, and the screws about them.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PhasePath
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Screw

/-!
# Directions moved to the first axis

A direction of three-space other than the first coordinate vector and its opposite can be moved to
either of them in the plane of the two. The screw about the moved direction has a phase at the old
direction, or at its opposite, which does not vanish.

## Main results

* `FurtherProofs.KuperbergFramed.axisMix`: the moved direction.
* `FurtherProofs.KuperbergFramed.phase_screw_axisMix_ne_zero`: the phase of the screw.
-/

open Set Manifold Manifold3.KKT TranslationFilling
open scoped Quaternion

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The direction `n`, moved to the first coordinate vector for `s = 1` and to its opposite for
`s = -1`. -/
def axisMix (s : ℝ) (n : VecThree) : VecThree :=
  ‖(1 - |s|) • n + s • EuclideanSpace.single 0 1‖⁻¹ •
    ((1 - |s|) • n + s • EuclideanSpace.single 0 1)

variable {s σ a : ℝ} {n : VecThree}

/-- The sum does not vanish. -/
theorem axisMix_sum_ne_zero (hn : ‖n‖ = 1) (h1 : n 0 ^ 2 ≠ 1) :
    (1 - |s|) • n + s • EuclideanSpace.single 0 1 ≠ (0 : VecThree) := fun h => by
  have h2 : ∀ i, (1 - |s|) * n i + s * (EuclideanSpace.single 0 1 : VecThree) i = 0 := fun i =>
    congrArg (fun v : VecThree => v i) h
  have e0 := h2 0
  have e1 := h2 1
  have e2 := h2 2
  have h3 := norm_sq_three n
  simp only [PiLp.single_apply, if_true, Fin.reduceEq, if_false, mul_one, mul_zero,
    add_zero] at e0 e1 e2
  rcases mul_eq_zero.1 e1 with h4 | h4
  · rw [h4, zero_mul, zero_add] at e0
    rw [e0, abs_zero] at h4
    norm_num at h4
  · rcases mul_eq_zero.1 e2 with h5 | h5
    · rw [h5, zero_mul, zero_add] at e0
      rw [e0, abs_zero] at h5
      norm_num at h5
    · rw [hn, h4, h5] at h3
      exact h1 (by linarith)

/-- The moved direction is a direction. -/
theorem norm_axisMix (hn : ‖n‖ = 1) (h1 : n 0 ^ 2 ≠ 1) : ‖axisMix s n‖ = 1 :=
  norm_smul_inv_norm (𝕜 := ℝ) (axisMix_sum_ne_zero hn h1)

/-- At the beginning nothing is moved. -/
theorem axisMix_zero (hn : ‖n‖ = 1) : axisMix 0 n = n := by
  simp [axisMix, hn]

/-- The end for positive parameters. -/
theorem axisMix_one (n : VecThree) : axisMix 1 n = EuclideanSpace.single 0 1 := by
  simp [axisMix]

/-- The end for negative parameters. -/
theorem axisMix_neg_one (n : VecThree) : axisMix (-1) n = -EuclideanSpace.single 0 1 := by
  simp [axisMix]

/-- The moved direction is the first coordinate vector or its opposite at the ends only. -/
theorem eq_of_axisMix_apply_zero (hn : ‖n‖ = 1) (h1 : n 0 ^ 2 ≠ 1) {c : ℝ} (hc : c ^ 2 = 1)
    (h : axisMix s n 0 = c) : s = c := by
  have h2 := norm_sq_three (axisMix s n)
  have h3 := norm_sq_three n
  rw [norm_axisMix hn h1, h] at h2
  rw [hn] at h3
  have h4 : axisMix s n 1 = 0 := by nlinarith
  have h5 : axisMix s n 2 = 0 := by nlinarith
  have h6 := inv_ne_zero (norm_ne_zero_iff.2 (axisMix_sum_ne_zero (s := s) hn h1))
  have h7 : 1 - |s| = 0 := by
    by_contra h7
    refine h1 ?_
    simp [axisMix, axisMix_sum_ne_zero hn h1, h7] at h4 h5
    rw [h4, h5] at h3
    linarith
  have h8 : |s| = 1 := by linarith
  rcases (abs_eq zero_le_one).1 h8 with rfl | rfl
  · rw [axisMix_one] at h
    simpa using h
  · rw [axisMix_neg_one] at h
    simpa using h

/-- The moved direction depends continuously on the parameter and the direction. -/
theorem continuousAt_axisMix {X : Type*} [TopologicalSpace X] {f : X → ℝ} {N : X → VecThree} {x : X}
    (hf : ContinuousAt f x) (hN : ContinuousAt N x) (hn : ‖N x‖ = 1) (h1 : N x 0 ^ 2 ≠ 1) :
    ContinuousAt (fun x => axisMix (f x) (N x)) x := by
  have h2 : ContinuousAt (fun x => (1 - |f x|) • N x + f x • (EuclideanSpace.single 0 1 : VecThree))
      x := ((continuousAt_const.sub hf.abs).smul hN).add (hf.smul continuousAt_const)
  exact (h2.norm.inv₀ (norm_ne_zero_iff.2 (axisMix_sum_ne_zero hn h1))).smul h2

/-- The coordinates of the phase of a screw. -/
theorem phase_screw_apply (a : ℝ) (u m : VecThree) : phase (screw a u) m =
    ⟨(1 + m 0) * Real.cos a + Real.sin a * (m 1 * u 2 - m 2 * u 1),
      (1 + m 0) * (Real.sin a * u 0) + Real.sin a * (m 1 * u 1 + m 2 * u 2)⟩ *
        (⟨Real.cos a, Real.sin a⟩ : ℂ) := by
  apply Complex.ext <;> simp [phase, screw] <;> ring

/-- **The phase of the screw** about a direction which is moved away from the direction `σ n` does
not vanish at the opposite of the latter. -/
theorem phase_screw_axisMix_ne_zero (hn : ‖n‖ = 1) (h1 : n 0 ^ 2 ≠ 1) (hσ : σ = 1 ∨ σ = -1)
    (hs : s = -σ * |s|) : phase (screw a (axisMix s n)) (-σ • n) ≠ 0 := by
  have h0 := inv_ne_zero (norm_ne_zero_iff.2 (axisMix_sum_ne_zero (s := s) hn h1))
  have h3 := norm_sq_three n
  rw [hn] at h3
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h4 : 1 - σ * n 0 ≠ 0 := fun h => h1 (by
    linear_combination -(σ * n 0 + 1) * h - n 0 ^ 2 * hσ2)
  have hcs := Real.sin_sq_add_cos_sq a
  have e : ∀ i, axisMix s n i = ‖(1 - |s|) • n + s • (EuclideanSpace.single 0 1 : VecThree)‖⁻¹ *
      ((1 - |s|) * n i + s * (EuclideanSpace.single 0 1 : VecThree) i) := fun i => rfl
  set w := ‖(1 - |s|) • n + s • (EuclideanSpace.single 0 1 : VecThree)‖⁻¹
  have e0 : axisMix s n 0 = w * ((1 - |s|) * n 0 + s) := by simpa using e 0
  have e1 : axisMix s n 1 = w * ((1 - |s|) * n 1) := by simpa using e 1
  have e2 : axisMix s n 2 = w * ((1 - |s|) * n 2) := by simpa using e 2
  have em : ∀ i, (-σ • n) i = -σ * n i := fun i => rfl
  rw [phase_screw_apply, e0, e1, e2, em, em, em]
  refine mul_ne_zero (fun h => ?_) fun h => ?_
  · have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.zero_re, Complex.zero_im] at hre him
    have h5 : (1 - σ * n 0) * Real.cos a = 0 := by linear_combination hre
    have h6 := (mul_eq_zero.1 h5).resolve_left h4
    have h7 : (1 - σ * n 0) * (Real.sin a * w) = 0 := by
      linear_combination -σ * him + σ * (Real.sin a * w * (1 - σ * n 0)) * hs +
        Real.sin a * w * (1 - |s|) * h3 + Real.sin a * w * (σ * n 0 * |s| - |s| -
          (1 - |s|) * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2)) * hσ2
    have h8 := (mul_eq_zero.1 ((mul_eq_zero.1 h7).resolve_left h4)).resolve_right h0
    rw [h6, h8] at hcs
    norm_num at hcs
  · have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.zero_re, Complex.zero_im] at hre him
    rw [hre, him] at hcs
    norm_num at hcs

end FurtherProofs.KuperbergFramed

end
