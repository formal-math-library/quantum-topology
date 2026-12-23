/-
Pairs of maps of a surface to the circle with one common negative point.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Pairs of maps to the circle with one common negative point

Two maps of a surface to the circle which are both `-1` at one point only, and independent there,
are a crossed pair.

## Main definition

* `FurtherProofs.PropertyP.IsCrossedPair`

## Main result

* `FurtherProofs.PropertyP.IsCrossedPair.comp_diffeomorph`
-/

open scoped ContDiff Manifold
open Function

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {R : Type*} [TopologicalSpace R] [ChartedSpace H R]

/-- The maps `a` and `b` of a surface to the unit circle are both `-1` at one point only, and there
their differentials are independent. -/
structure IsCrossedPair (a b : R → ℂ) : Prop where
  contMDiff_left : ContMDiff I 𝓘(ℝ, ℂ) ∞ a
  norm_left (r : R) : ‖a r‖ = 1
  contMDiff_right : ContMDiff I 𝓘(ℝ, ℂ) ∞ b
  norm_right (r : R) : ‖b r‖ = 1
  exists_iff : ∃ r₀, (∀ r, a r = -1 ∧ b r = -1 ↔ r = r₀) ∧
    Surjective (mfderiv I 𝓘(ℝ, ℝ × ℝ) (fun r => ((a r).im, (b r).im)) r₀)

variable {I} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {R' : Type*} [TopologicalSpace R']
  [ChartedSpace H' R']

/-- A diffeomorphism carries crossed pairs to crossed pairs. -/
theorem IsCrossedPair.comp_diffeomorph {a b : R → ℂ} (h : IsCrossedPair I a b)
    (Φ : R' ≃ₘ^∞⟮J, I⟯ R) : IsCrossedPair J (a ∘ Φ) (b ∘ Φ) where
  contMDiff_left := h.contMDiff_left.comp Φ.contMDiff
  norm_left r := h.norm_left (Φ r)
  contMDiff_right := h.contMDiff_right.comp Φ.contMDiff
  norm_right r := h.norm_right (Φ r)
  exists_iff := by
    obtain ⟨r₀, h0, h1⟩ := h.exists_iff
    obtain ⟨r₁, rfl⟩ := Φ.surjective r₀
    refine ⟨r₁, fun r => (h0 (Φ r)).trans Φ.injective.eq_iff, ?_⟩
    have h2 : MDifferentiableAt I 𝓘(ℝ, ℝ × ℝ) (fun r => ((a r).im, (b r).im)) (Φ r₁) :=
      ((Complex.imCLM.contDiff.comp_contMDiff h.contMDiff_left).prodMk_space
        (Complex.imCLM.contDiff.comp_contMDiff h.contMDiff_right)).mdifferentiableAt (by simp)
    have h3 := Φ.contMDiff.mdifferentiableAt (x := r₁) (by simp)
    have h4 := mfderiv_comp r₁ h2 h3
    have h5 : Surjective (mfderiv J I Φ r₁) :=
      (Φ.mfderivToContinuousLinearEquiv (by simp) r₁).surjective
    exact h4 ▸ h1.comp h5

end FurtherProofs.PropertyP
