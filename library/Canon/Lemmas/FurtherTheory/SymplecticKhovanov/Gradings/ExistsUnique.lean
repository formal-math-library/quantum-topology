import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Degree
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Unique

/-!
# Graded Lagrangian planes have one degree

Two transverse Lagrangian planes with lifts of their squared phases have exactly one Maslov degree.
-/

open Module EmbeddedKahler

namespace FurtherTheory.SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}

/-- **Two transverse graded Lagrangian planes have exactly one degree**: the number
`a₁ - a₀ + d - ∑ α_j` is an integer, and it is the same for every common orthonormal basis. -/
theorem existsUnique_hasMaslovDegree {Y : Set E} {y : E} {T : Submodule ℂ E}
    [FiniteDimensional ℂ T] (hT : finrank ℂ T = d) (hY : T.restrictScalars ℝ = tangent Y y)
    {Λ₀ Λ₁ : Submodule ℝ E} (hΛ₀ : Λ₀ ≤ tangent Y y) (hΛ₁ : Λ₁ ≤ tangent Y y)
    (hω₀ : ∀ v ∈ Λ₀, ∀ w ∈ Λ₀, symplecticForm v w = 0)
    (hω₁ : ∀ v ∈ Λ₁, ∀ w ∈ Λ₁, symplecticForm v w = 0) (h : Λ₀ ⊓ Λ₁ = ⊥)
    {η : E [⋀^Fin d]→ₗ[ℂ] ℂ} {a₀ a₁ : ℝ}
    (h₀ : HasSquaredPhase η Λ₀ (Circle.exp (2 * Real.pi * a₀)))
    (h₁ : HasSquaredPhase η Λ₁ (Circle.exp (2 * Real.pi * a₁))) :
    ∃! k : ℤ, HasMaslovDegree Y y Λ₀ a₀ Λ₁ a₁ k :=
  have ⟨k, hk⟩ := exists_hasMaslovDegree hT hY hΛ₀ hΛ₁ hω₀ hω₁ h h₀ h₁
  ⟨k, hk, fun _ h' => hasMaslovDegree_unique h' hk⟩

end FurtherTheory.SymplecticKhovanov
