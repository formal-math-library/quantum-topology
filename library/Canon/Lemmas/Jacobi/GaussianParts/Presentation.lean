import Canon.Lemmas.Jacobi.GaussianParts.Perturbation

/-!
# Gaussian series as products

A series of coloured diagrams is Gaussian with a symmetric matrix exactly when it is the exponential
of half the quadratic of the matrix times a series without strut components, and this series is
unique.

## Main results

* `Jacobi.isGaussian_iff_existsUnique`: the product.
-/

noncomputable section

namespace Jacobi

open GaussianParts

variable {k : Type*} [Field k] [CharZero k] {p : ℕ} {Λ : Matrix (Colour p) (Colour p) k}
  {G : GradedCompletion (TangleSpace.degreePart k (colourKinds p))}

/-- **Gaussian series as products.**  The series `G` is Gaussian with the symmetric matrix `Λ`
exactly when `G = exp (½ ∑ x y, Λ x y • s_{xy}) ⊔ P` for exactly one series `P` of diagrams none of
whose components is a strut. -/
theorem isGaussian_iff_existsUnique :
    IsGaussian Λ G ↔ Λ.IsSymm ∧
      ∃! P : GradedCompletion (TangleSpace.degreePart k (colourKinds p)),
        (∀ d, GradedCompletion.component _ d P ∈ strutFreePart k p) ∧ G = quadraticExp Λ * P := by
  refine ⟨fun h => ⟨h.1, gaussianPerturbation Λ G, ⟨h.2, ?_⟩, ?_⟩, ?_⟩
  · have h1 := quadraticExp_neg_mul (-Λ)
    rw [neg_neg] at h1
    rw [gaussianPerturbation, ← mul_assoc, h1, one_mul]
  · rintro P ⟨-, rfl⟩
    exact (gaussianPerturbation_quadraticExp_mul Λ P).symm
  · rintro ⟨hΛ, P, ⟨hP, rfl⟩, -⟩
    exact ⟨hΛ, fun d => (gaussianPerturbation_quadraticExp_mul Λ P).symm ▸ hP d⟩

end Jacobi
