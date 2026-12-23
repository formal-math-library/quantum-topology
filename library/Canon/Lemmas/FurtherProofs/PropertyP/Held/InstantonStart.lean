/-
Connections of charge two between flat connections on a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTransform
import Canon.Lemmas.FurtherProofs.PropertyP.EndParameter.Weight
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Count
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.NeckFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Cover

/-!
# Starts of instantons

## Main definition

* `FurtherProofs.PropertyP.IsInstantonStart`: connections of charge two on the product of the line
  with a neck which are flat far out and near which all anti-self-dual connections are regular.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Filter Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [MulAction (Fin 2 → ℤˣ) M] {e : Fin 4 → (x : M) → TangentSpace I x} {θ : M → ℝ}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}

/-- The connection `A₀` on the product of the line with a neck has the charge two.  Far out it does
not depend on time and is flat, and its holonomies round the loops on the upper sheet are `σ`.
There are anti-self-dual connections near it.  At those which are exponentially close to it the
deformation operators with small weights are onto, and their kernels have dimension two. -/
structure IsInstantonStart (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e pairTwist)
    (hθ : IsExhaustion e θ) (hθG : ∀ (g : Fin 2 → ℤˣ) (x : M), θ (g • x) = θ x)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (d d' : Fin 3 → Fin 2 → ℤˣ)
    (up low : ℝ × ℂ → N) (τ : M → ℝ) (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : ℝ × N → M) (σ : ℤˣ)
    (A₀ : Fin 4 → M → ℍ[ℝ]) : Prop where
  isConnection : IsConnection I pairTwist A₀
  charge_eq : charge he A₀ = 2
  nonempty : (solutionsNear he (0 : Perturbation (I := I) e pairTwist) A₀).Nonempty
  exists_left : ∃ x s g g', IsConnection (𝓡 3) pairTwist x ∧
    IsNeckFrame hf pairTwist d d' up low x s g g' ∧ s 0 = σ ∧ s 1 = σ ∧
      ∀ᶠ t in atBot, IsConstantAt R j A₀ x t
  exists_right : ∃ x s g g', IsConnection (𝓡 3) pairTwist x ∧
    IsNeckFrame hf pairTwist d d' up low x s g g' ∧ s 0 = σ ∧ s 1 = σ ∧
      ∀ᶠ t in atTop, IsConstantAt R j A₀ x t
  exists_forall_surjective : ∃ μ > 0, ∀ δ ∈ Ioc 0 μ, ∀ m > δ,
    ∀ A ∈ solutionsNear he (0 : Perturbation (I := I) e pairTwist) A₀,
      (∃ K : ℝ, ∀ x, ‖toForm (A - A₀) x‖ ≤ K * Real.exp (-(m * |τ x|))) →
        ∀ (hA : IsConnection I pairTwist A)
          (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)),
          Function.Surjective (weightedDeformation ht hA hm hθ hθG δ) ∧
            finrank ℝ (weightedDeformation ht hA hm hθ hθG δ).ker = 2

end FurtherProofs.PropertyP
