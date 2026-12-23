/-
The Maurer–Cartan forms along a map from a normed space to the invertible elements of an algebra.
-/
import Canon.Lemmas.Links3.LieGroup.MaurerCartan

/-!
# The Maurer–Cartan forms on a normed space

For a map `k` from a normed space to the group of units of a complete normed algebra, the forms
`k⁻¹ dk` and `dk k⁻¹` are the products in the algebra of the inverse of `k` and its derivative.
This holds at every point: where `k` is not differentiable, both sides are zero.
-/

open scoped Manifold ContDiff

universe u

namespace Published3.Links.UnitsForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {R : Type u} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- A map to the units is differentiable where it is differentiable as a map to the algebra. -/
theorem mdifferentiableAt_of_val {k : E → Rˣ} {x : E}
    (h : DifferentiableAt ℝ (fun y => (k y : R)) x) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, R) k x := by
  have hm := h.mdifferentiableAt
  rw [mdifferentiableAt_iff] at hm ⊢
  exact ⟨Units.isOpenEmbedding_val.isInducing.continuousAt_iff.2 hm.1, hm.2⟩

/-- The form `k⁻¹ dk` on a vector. -/
theorem pullbackMaurerCartan_eq_mul_fderiv (k : E → Rˣ) (x v : E) :
    pullbackMaurerCartan 𝓘(ℝ, E) 𝓘(ℝ, R) k x ![v] =
      (((k x)⁻¹ : Rˣ) : R) * fderiv ℝ (fun y => (k y : R)) x v := by
  by_cases h : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, R) k x
  · exact (pullbackMaurerCartan_units_apply h v).trans
      (congrArg (fun L : E →L[ℝ] R => (((k x)⁻¹ : Rˣ) : R) * L v) mfderiv_eq_fderiv)
  · have h1 : pullbackMaurerCartan 𝓘(ℝ, E) 𝓘(ℝ, R) k x ![v] = 0 := by
      show (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (fun h : Rˣ => (k x)⁻¹ * h) (k x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) k x v) : R) = 0
      rw [mfderiv_zero_of_not_mdifferentiableAt h]
      exact map_zero _
    rw [fderiv_zero_of_not_differentiableAt fun hd => h (mdifferentiableAt_of_val hd)]
    exact h1.trans (mul_zero _).symm

/-- The form `dk k⁻¹` on a vector. -/
theorem pullbackRightMaurerCartan_eq_fderiv_mul (k : E → Rˣ) (x v : E) :
    pullbackRightMaurerCartan 𝓘(ℝ, E) 𝓘(ℝ, R) k x ![v] =
      fderiv ℝ (fun y => (k y : R)) x v * (((k x)⁻¹ : Rˣ) : R) := by
  by_cases h : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, R) k x
  · exact (pullbackRightMaurerCartan_units_apply h v).trans
      (congrArg (fun L : E →L[ℝ] R => L v * (((k x)⁻¹ : Rˣ) : R)) mfderiv_eq_fderiv)
  · have h1 : pullbackRightMaurerCartan 𝓘(ℝ, E) 𝓘(ℝ, R) k x ![v] = 0 := by
      show (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (fun h : Rˣ => h * (k x)⁻¹) (k x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) k x v) : R) = 0
      rw [mfderiv_zero_of_not_mdifferentiableAt h]
      exact map_zero _
    rw [fderiv_zero_of_not_differentiableAt fun hd => h (mdifferentiableAt_of_val hd)]
    exact h1.trans (zero_mul _).symm

end Published3.Links.UnitsForms
