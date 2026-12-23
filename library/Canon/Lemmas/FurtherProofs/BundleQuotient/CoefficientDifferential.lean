/-
The differential of a homomorphism to the points of an affine group in coefficients.
-/
import Canon.Lemmas.Lie.RepresentationDifferential
import Canon.Lie.ComplexificationDifferential
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Differentials of coefficients

## Main result

* `BundleQuotient.toForm_eq_repDeriv`: the differential of a homomorphism to the points of an affine
  group scheme takes the coefficients of a representation to the differential of the representation.
-/

noncomputable section

open HopfAlgebra LieGroup.ChartCalculus
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace BundleQuotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] {A : Type*} [CommRing A] [HopfAlgebra ℂ A]
  {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} {δ : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℝ] PointDerivation ℂ A}

/-- The values of the differential at the coefficients of a representation are the entries of the
differential of the representation. -/
theorem toForm_eq_repDeriv (hδ : IsDifferential 𝓘(ℝ, E) ι δ) {n : ℕ} {c : Fin n → Fin n → A}
    {ρ : G →* Matrix (Fin n) (Fin n) ℂ} (hρ : Continuous ρ)
    (hc : ∀ g i j, ρ g i j = (ι g).ofConv (c i j)) (X : GroupLieAlgebra 𝓘(ℝ, E) G)
    (i j : Fin n) :
    PointDerivation.toForm ℂ A (δ X) (c i j) = LieGroup.repDeriv (E := E) ρ X i j := by
  obtain ⟨D, hD, h⟩ := hδ (c i j)
  let D' : E →L[ℝ] ℂ := D
  have h₁ : HasFDerivAt (fun a => (ι (param 𝓘(ℝ, E) G a)).ofConv (c i j)) D'
      (origin 𝓘(ℝ, E) G) := by
    have h' : HasFDerivWithinAt (fun a => (ι (param 𝓘(ℝ, E) G a)).ofConv (c i j)) D'
        (Set.range 𝓘(ℝ, E)) (origin 𝓘(ℝ, E) G) := hD.2
    rwa [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h'
  have h₂ : HasFDerivAt (fun a => (ι (param 𝓘(ℝ, E) G a)).ofConv (c i j))
      ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).comp
        (LieGroup.repDeriv (E := E) ρ)) (origin 𝓘(ℝ, E) G) := by
    simp only [← hc]
    exact (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).hasFDerivAt.comp _
      (LieGroup.differentiableAt_rep_param hρ).hasFDerivAt
  exact (h X).trans (congrArg (fun L : E →L[ℝ] ℂ => L X) (h₁.unique h₂))

end BundleQuotient

end
