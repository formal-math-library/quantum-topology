/-
The differential of a function at the velocity of a smooth circle.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Transport

/-!
# The differential at a velocity

The differential of a function at the velocity of a smooth circle on a surface is the derivative
of the function along the circle.

## Main results

* `FarFloer.Sutured.mfderiv_velocity_eq_comp`.
-/

open scoped Manifold ContDiff
open HeegaardFloer (velocity)

noncomputable section

namespace FarFloer.Sutured

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The differential of a function at the velocity of a curve is that of the function along the
curve. -/
theorem mfderiv_velocity_eq_comp {c : Circle → X} (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {s : Circle}
    {φ : X → ℝ} (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ (c s)) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ (c s) (velocity c s) =
      mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (φ ∘ c) s
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun θ => s * Circle.exp θ) 0 (1 : ℝ)) := by
  have hd := FloerAnalysis.MOV.mdifferentiableAt_angle hc s 0
  have h0 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun θ : ℝ => s * Circle.exp θ) 0 :=
    (contMDiff_const.mul contMDiff_circleExp).mdifferentiable (n := ∞) (by simp) 0
  have hs : s * Circle.exp 0 = s := by simp
  rw [FloerAnalysis.MOV.velocity_eq_mfderiv hd]
  have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (g := φ) (f := fun θ : ℝ => c (s * Circle.exp θ)) 0
    (show MDifferentiableAt _ _ φ (c (s * Circle.exp 0)) by rw [hs]; exact hφ) hd
  have h2 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (g := φ ∘ c) (f := fun θ : ℝ => s * Circle.exp θ) 0
    (show MDifferentiableAt _ _ (φ ∘ c) (s * Circle.exp 0) by
      rw [hs]; exact hφ.comp s (hc.mdifferentiable (by simp) s)) h0
  have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (φ ∘ fun θ : ℝ => c (s * Circle.exp θ)) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((φ ∘ c) ∘ fun θ : ℝ => s * Circle.exp θ) 0 (1 : ℝ) := rfl
  rw [h1, h2, hs] at h3
  exact h3

end FarFloer.Sutured
