/-
Products of circle-valued maps and sums of closed one-forms with integral periods.
-/
import Canon.Manifold.Period
import Mathlib.Topology.Homotopy.Lifting

/-!
# The class of a product of circle-valued maps

The class in `H¹(X; ℤ) = Hom(H₁(X), ℤ)` of the product of two maps to the unit circle is the sum
of their classes, and on a manifold the angular form of the product of two smooth maps to the
unit circle is the sum of their angular forms.  Hence the sum of two closed one-forms with
integral periods has integral periods, the sums of the periods.

## Main results

* `Manifold.angularForm_mul`: the angular form of a product of maps of modulus one.
-/

universe u

open CategoryTheory
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- The angular form of the product of two maps of modulus one, differentiable at a point, is
there the sum of their angular forms. -/
theorem angularForm_mul {F₁ F₂ : M → ℂ} {x : M} (hF₁ : MDifferentiableAt I 𝓘(ℝ, ℂ) F₁ x)
    (hF₂ : MDifferentiableAt I 𝓘(ℝ, ℂ) F₂ x) (h₁ : ‖F₁ x‖ = 1) (h₂ : ‖F₂ x‖ = 1) :
    angularForm I (fun y => F₁ y * F₂ y) x = angularForm I F₁ x + angularForm I F₂ x := by
  obtain ⟨d₁, hd₁⟩ : ∃ d : E →L[ℝ] ℂ, HasMFDerivAt I 𝓘(ℝ, ℂ) F₁ x d := ⟨_, hF₁.hasMFDerivAt⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d : E →L[ℝ] ℂ, HasMFDerivAt I 𝓘(ℝ, ℂ) F₂ x d := ⟨_, hF₂.hasMFDerivAt⟩
  have hmul : mfderiv I 𝓘(ℝ, ℂ) (fun y => F₁ y * F₂ y) x = F₁ x • d₂ + F₂ x • d₁ :=
    (hd₁.mul hd₂).mfderiv
  have hc₁ : starRingEnd ℂ (F₁ x) * F₁ x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h₁]
    simp
  have hc₂ : starRingEnd ℂ (F₂ x) * F₂ x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h₂]
    simp
  unfold angularForm
  rw [hmul, hd₁.mfderiv, hd₂.mfderiv]
  refine ContinuousAlternatingMap.ext fun v => ?_
  show (2 * Real.pi)⁻¹ * (starRingEnd ℂ (F₁ x * F₂ x) *
      (F₁ x * d₂ (v 0) + F₂ x * d₁ (v 0))).im =
    (2 * Real.pi)⁻¹ * (starRingEnd ℂ (F₁ x) * d₁ (v 0)).im +
      (2 * Real.pi)⁻¹ * (starRingEnd ℂ (F₂ x) * d₂ (v 0)).im
  have h5 : starRingEnd ℂ (F₁ x * F₂ x) * (F₁ x * d₂ (v 0) + F₂ x * d₁ (v 0)) =
      starRingEnd ℂ (F₁ x) * d₁ (v 0) + starRingEnd ℂ (F₂ x) * d₂ (v 0) := by
    rw [map_mul]
    linear_combination (starRingEnd ℂ (F₂ x) * d₂ (v 0)) * hc₁ +
      (starRingEnd ℂ (F₁ x) * d₁ (v 0)) * hc₂
  rw [h5, Complex.add_im]
  ring

end FurtherProofs.RationalSurgery.Manifold
