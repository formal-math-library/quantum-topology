/-
Unit quaternions with given conjugations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Cover
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Conjugations with unit quaternions

A conjugation with a unit quaternion determines the quaternion up to sign.  So a smooth family of
conjugations comes from unit quaternions which are smooth up to sign.

## Main results

* `FurtherProofs.PropertyP.eq_or_eq_neg_of_forall_conj`: the quaternion up to sign.
* `FurtherProofs.PropertyP.exists_contMDiffAt_of_conj`: smooth families.
-/

open scoped ContDiff Quaternion Topology
open Manifold

namespace FurtherProofs.PropertyP

/-- The real part of a quaternion as a sum over the units. -/
theorem sub_conj_eq_re {i j : ℍ[ℝ]} (hi : i = ⟨0, 1, 0, 0⟩) (hj : j = ⟨0, 0, 1, 0⟩) (y : ℍ[ℝ]) :
    y - i * y * i - j * y * j - i * j * y * (i * j) = ((4 * y.re : ℝ) : ℍ[ℝ]) := by
  have h0 : i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 := by simp [hi]
  have h1 : j.re = 0 ∧ j.imI = 0 ∧ j.imJ = 1 ∧ j.imK = 0 := by simp [hj]
  ext
  all_goals simp [h0, h1]
  ring

/-- The real part of a quaternion as a sum over conjugations. -/
private theorem sub_conj_eq (r y : ℍ[ℝ]) :
    r * y - r * unitI * y * unitI - r * unitJ * y * unitJ -
      r * (unitI * unitJ) * y * (unitI * unitJ) = (4 * y.re) • r := by
  have h1 := congrArg (r * ·) (sub_conj_eq_re (i := unitI) (j := unitJ) rfl rfl y)
  simp only [mul_sub, Quaternion.mul_coe_eq_smul] at h1
  rw [← h1]
  simp only [mul_assoc]

/-- Unit quaternions with the same conjugation are equal up to sign. -/
theorem eq_or_eq_neg_of_forall_conj {p r : ℍ[ℝ]} (hp : ‖p‖ = 1) (hr : ‖r‖ = 1)
    (h : ∀ v, p * v * p⁻¹ = r * v * r⁻¹) : p = r ∨ p = -r := by
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by simp [hp])
  have hr0 : r ≠ 0 := norm_ne_zero_iff.1 (by simp [hr])
  have h1 := sub_conj_eq r (r⁻¹ * p)
  have h2 : ∀ v, r * v * (r⁻¹ * p) = p * v := fun v => by
    rw [← mul_assoc, ← h, inv_mul_cancel_right₀ hp0]
  have h3 : unitI * unitJ * (unitI * unitJ) = -1 := by
    rw [mul_assoc, ← mul_assoc unitJ, unitJ_mul_unitI, neg_mul, mul_assoc unitI, unitJ_mul_self,
      mul_neg_one, neg_neg, unitI_mul_self]
  rw [h2, h2, h2, mul_inv_cancel_left₀ hr0, mul_assoc p, mul_assoc p, mul_assoc p, unitI_mul_self,
    unitJ_mul_self, h3, mul_smul] at h1
  have h4 : p = (r⁻¹ * p).re • r := by
    refine smul_right_injective ℍ[ℝ] (four_ne_zero (α := ℝ)) (Eq.trans ?_ h1)
    simp only [mul_neg_one]
    module
  have h5 := congrArg norm h4
  rw [norm_smul, hp, hr, mul_one, Real.norm_eq_abs, eq_comm, abs_eq zero_le_one] at h5
  rcases h5 with h5 | h5 <;> rw [h5] at h4
  exacts [.inl (h4.trans (one_smul _ _)), .inr (h4.trans (neg_one_smul _ _))]

section Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {T : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {w : M → ℍ[ℝ]} {x : M}

/-- If the conjugations with unit quaternions are smooth, then so are these up to sign. -/
theorem exists_contMDiffAt_of_conj (hT : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ T x)
    (hw : ∀ y, ‖w y‖ = 1) (h : ∀ᶠ y in 𝓝 x, ∀ v, T y v = w y * v * (w y)⁻¹) :
    ∃ u : M → ℍ[ℝ], ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x ∧ ∀ᶠ y in 𝓝 x, w y = u y ∨ w y = -u y := by
  have h0 : ∀ y, w y ≠ 0 := fun y => norm_ne_zero_iff.1 (by simp [hw])
  let s : M → ℍ[ℝ] := fun y => w x - T y unitI * w x * unitI - T y unitJ * w x * unitJ -
    T y (unitI * unitJ) * w x * (unitI * unitJ)
  have hs : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ s x := by
    have h1 : ContDiff ℝ ∞ fun R : ℍ[ℝ] →L[ℝ] ℍ[ℝ] => w x - R unitI * w x * unitI -
      R unitJ * w x * unitJ - R (unitI * unitJ) * w x * (unitI * unitJ) := by fun_prop
    exact h1.contDiffAt.comp_contMDiffAt hT
  have h1 : ∀ᶠ y in 𝓝 x, s y = (4 * ((w y)⁻¹ * w x).re) • w y := by
    filter_upwards [h] with y hy
    rw [← sub_conj_eq]
    simp only [s, hy, mul_assoc, mul_inv_cancel_left₀ (h0 y)]
  have h2 : s x ≠ 0 := by
    rw [h1.self_of_nhds, inv_mul_cancel₀ (h0 x)]
    simpa using h0 x
  refine ⟨fun y => ‖s y‖⁻¹ • s y, ?_, ?_⟩
  · have h3 : ContDiffAt ℝ ∞ (fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) (s x) :=
      ((contDiffAt_norm ℝ h2).inv (norm_ne_zero_iff.2 h2)).smul contDiffAt_id
    exact h3.comp_contMDiffAt hs
  · filter_upwards [h1, hs.continuousAt.eventually_ne h2] with y h3 h4
    have h5 : 4 * ((w y)⁻¹ * w x).re ≠ 0 := fun h5 => h4 (by rw [h3, h5, zero_smul])
    have h6 : ‖s y‖ = |4 * ((w y)⁻¹ * w x).re| := by
      rw [h3, norm_smul, hw, mul_one, Real.norm_eq_abs]
    rw [h6, h3, smul_smul]
    rcases abs_choice (4 * ((w y)⁻¹ * w x).re) with h7 | h7 <;> rw [h7]
    · exact .inl (by rw [inv_mul_cancel₀ h5, one_smul])
    · exact .inr (by rw [inv_neg, neg_mul, inv_mul_cancel₀ h5, neg_smul, one_smul, neg_neg])

end Lift

end FurtherProofs.PropertyP
