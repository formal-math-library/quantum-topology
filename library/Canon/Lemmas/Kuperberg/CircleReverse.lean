/-
The velocity of a closed curve run backwards, in frame coordinates.
-/
import Canon.Kuperberg.FramedDiagram
import Canon.Lemmas.Manifold3.HeegaardReverse

/-!
# Reversing a circle of a framed diagram

The closed curve `z ↦ c z⁻¹` runs through the points of `c` in the opposite direction: its point
at the angle `s` is the point of `c` at the angle `2π - s`.

## Main results

* `Kuperberg.frameVelocity_inv`: in frame coordinates, the velocity of `z ↦ c z⁻¹` at the angle
  `τ` is the opposite of the velocity of `c` at the angle `2π - τ`.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter

namespace Kuperberg

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {c : Circle → M}

/-- Reversing the direction of a closed curve: the velocity of `z ↦ c z⁻¹` at the angle `τ`,
in frame coordinates, is the opposite of the velocity of `c` at the angle `2π - τ`. -/
theorem frameVelocity_inv {τ : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) (2 * π - τ)) :
    frameVelocity F (fun z => c z⁻¹) τ = -frameVelocity F c (2 * π - τ) := by
  have hfun : (fun s : ℝ => (fun z : Circle => c z⁻¹) (Circle.exp s)) =
      (fun u : ℝ => c (Circle.exp u)) ∘ fun s : ℝ => 2 * π - s := by
    funext s
    simp only [Function.comp_apply, Manifold3.circle_exp_two_pi_sub]
  have hd : HasDerivAt (fun s : ℝ => 2 * π - s) (-1) τ := by
    simpa using (hasDerivAt_id τ).const_sub (2 * π)
  have hA : (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => (fun z : Circle => c z⁻¹) (Circle.exp s)) τ
      (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      -(mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => c (Circle.exp u)) (2 * π - τ) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3)) := by
    rw [hfun, mfderiv_comp τ hc hd.differentiableAt.mdifferentiableAt]
    have e : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 2 * π - s) τ (1 : ℝ) : ℝ) = (-1 : ℝ) := by
      rw [mfderiv_eq_fderiv]
      exact hd.deriv
    change mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => c (Circle.exp u)) (2 * π - τ)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 2 * π - s) τ (1 : ℝ)) = _
    rw [e]
    exact map_neg (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => c (Circle.exp u)) (2 * π - τ)) (1 : ℝ)
  have hB : ∀ p q : M, p = q → ∀ v : EuclideanSpace ℝ (Fin 3),
      ((F p).symm v : EuclideanSpace ℝ (Fin 3)) = (F q).symm v := by
    rintro p q rfl v
    rfl
  have hpq : (fun z : Circle => c z⁻¹) (Circle.exp τ) = c (Circle.exp (2 * π - τ)) := by
    simp only [Manifold3.circle_exp_two_pi_sub]
  unfold frameVelocity
  exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) =>
      ((F ((fun z : Circle => c z⁻¹) (Circle.exp τ))).symm v : EuclideanSpace ℝ (Fin 3))) hA).trans
    ((hB _ _ hpq _).trans (map_neg (F (c (Circle.exp (2 * π - τ)))).symm _))

end Kuperberg
