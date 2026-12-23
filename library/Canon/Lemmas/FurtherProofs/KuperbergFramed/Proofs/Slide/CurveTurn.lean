/-
The rotation of a circle along a curve in a chart of the surface.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BasePoint.SlitAngles
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide.TurnLift

/-!
# Rotation along a curve in a chart

A circle on the surface runs along a curve of the plane in a chart. Its velocity, seen from the
combing, has the angle which the direction of the curve has.

## Main results

* `turnVector_mfderiv_eq`: the image of a vector of the plane.
* `IsTurnLift.isAngleOn_velocity`: the angle along the circle.
-/

open Set Filter Kuperberg
open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.KuperbergFramed

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {h : M → ℝ} {G : ℂ → M}
  {c : Circle → M}

/-- The image of a vector of the plane, seen from the combing. -/
theorem turnVector_mfderiv_eq (z w : ℂ) :
    turnVector F h (G z) (mfderiv 𝓘(ℝ, ℂ) I G z w) =
      w.re * turnVector F h (G z) (mfderiv 𝓘(ℝ, ℂ) I G z (1 : ℂ)) +
        w.im * turnVector F h (G z) (mfderiv 𝓘(ℝ, ℂ) I G z Complex.I) := by
  have h1 : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
  have h2 := (mfderiv 𝓘(ℝ, ℂ) I G z).map_add (w.re • (1 : ℂ)) (w.im • Complex.I)
  have h3 := (mfderiv 𝓘(ℝ, ℂ) I G z).map_smul w.re (1 : ℂ)
  have h4 := (mfderiv 𝓘(ℝ, ℂ) I G z).map_smul w.im Complex.I
  rw [← turnVector_smul, ← turnVector_smul, ← turnVector_add]
  refine congrArg (turnVector F h (G z)) ?_
  refine (congrArg (mfderiv 𝓘(ℝ, ℂ) I G z) h1).trans (h2.trans ?_)
  exact congrArg₂ (· + ·) h3 h4

/-- **The angle along a circle** which runs along the curve `ζ` of the chart `G`: at the parameter
`s r` of the circle the curve has the velocity with the angle `φ r`, in the direction of the
circle. -/
theorem IsTurnLift.isAngleOn_velocity {Λ : ℂ → ℝ → ℝ} {D : Set ℂ}
    (hΛ : IsTurnLift (fun z => turnVector F h (G z) (mfderiv 𝓘(ℝ, ℂ) I G z (1 : ℂ)))
      (fun z => turnVector F h (G z) (mfderiv 𝓘(ℝ, ℂ) I G z Complex.I)) Λ D) {S : Set ℝ}
    {ζ : ℝ → ℂ} {φ s : ℝ → ℝ} (hζD : MapsTo ζ S D) (hφ : ContinuousOn φ S)
    (hG : ∀ z ∈ D, MDifferentiableAt 𝓘(ℝ, ℂ) I G z)
    (hc : MDifferentiable 𝓘(ℝ, ℝ) I fun s : ℝ => c (Circle.exp s))
    (hS : ∀ r ∈ S, (∀ᶠ y in 𝓝 r, G (ζ y) = c (Circle.exp (s y))) ∧ ∃ q ρ : ℝ, q ≠ 0 ∧ 0 < ρ ∧
      HasDerivAt s q r ∧ HasDerivAt ζ (q * (ρ * Complex.exp ((2 * π * φ r : ℝ) * Complex.I))) r) :
    IsAngleOn (fun r => turnVector F h (c (Circle.exp (s r)))
      (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) (s r) (1 : ℝ)))
      (fun r => Λ (ζ r) (φ r)) S := by
  have hζ : ContinuousOn ζ S := fun r hr => by
    obtain ⟨-, q, ρ, -, -, -, h1⟩ := hS r hr
    exact h1.continuousAt.continuousWithinAt
  refine (hΛ.isAngleOn.comp (φ := fun r => (ζ r, φ r)) (hζ.prodMk hφ) fun r hr =>
    ⟨hζD hr, mem_univ _⟩).of_pos fun r hr => ?_
  obtain ⟨h1, q, ρ, hq, hρ, hs, h2⟩ := hS r hr
  refine ⟨ρ, hρ, ?_⟩
  have h3 := turnVector_mfderiv_eq_mul (F := F) (h := h) (hG _ (hζD hr)) h2 hs (hc _) h1
  rw [turnVector_mfderiv_eq] at h3
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  refine mul_left_cancel₀ hq' (h3.symm.trans ?_)
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  push_cast
  ring

end FurtherProofs.KuperbergFramed
