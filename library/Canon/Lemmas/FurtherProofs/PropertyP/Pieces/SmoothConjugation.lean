/-
Unit quaternions with smooth conjugations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.RotationLift

/-!
# Smooth lifts of conjugations

Unit quaternions whose conjugations depend smoothly on a point are smooth near each point, up to
signs.

## Main result

* `FurtherProofs.PropertyP.exists_contMDiffAt_of_conj`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

namespace FurtherProofs.PropertyP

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

end FurtherProofs.PropertyP
