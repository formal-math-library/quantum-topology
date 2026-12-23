import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Degree

/-!
# The squared phase of a Lagrangian plane by orthonormal bases

## Main results

* `EmbeddedKahler.hasSquaredPhase_iff_orthonormal`: the squared phase of a Lagrangian plane is the
  square of the value of the volume form on any orthonormal basis, divided by the square of its
  modulus.
-/

open Set Module
open scoped InnerProductSpace

namespace EmbeddedKahler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}

/-- **The squared phase of a Lagrangian plane.**  Let `T` be a complex inner product space of
dimension `d`, here a tangent space of a Kähler submanifold, and let `Λ` be a Lagrangian plane in it.
Then `Λ` has the squared phase `z` for `η` exactly when for every orthonormal basis `e` of `Λ` the
value `η e` is not zero and `z = η(e)² / |η(e)|²`. -/
theorem hasSquaredPhase_iff_orthonormal {T : Submodule ℂ E} [FiniteDimensional ℂ T]
    (hT : finrank ℂ T = d) {Λ : Submodule ℝ E} (h : Λ ≤ T.restrictScalars ℝ)
    (hd : finrank ℝ Λ = d) (hΛ : ∀ v ∈ Λ, ∀ w ∈ Λ, (⟪v, w⟫_ℂ).im = 0)
    {η : E [⋀^Fin d]→ₗ[ℂ] ℂ} {z : Circle} :
    HasSquaredPhase η Λ z ↔ ∀ e : Fin d → E, Orthonormal ℂ e → Submodule.span ℝ (range e) = Λ →
      η e ≠ 0 ∧ (z : ℂ) = η e ^ 2 / (‖η e‖ : ℂ) ^ 2 := by
  refine ⟨fun hz e he hs => FurtherTheory.SymplecticKhovanov.phase_eq_of_basis hz
    (he.linearIndependent.restrict_scalars' ℝ) hs, fun H => ?_⟩
  obtain ⟨e, he, -, rfl⟩ :=
    FurtherTheory.SymplecticKhovanov.exists_orthonormal_basis_of_isotropic hT h hd hΛ
  refine ⟨Basis.span (he.linearIndependent.restrict_scalars' ℝ), ?_⟩
  rw [show (fun i => (Basis.span (he.linearIndependent.restrict_scalars' ℝ) i : E)) = e from
    funext fun i => congrArg _ (Basis.span_apply _ i)]
  exact H e he rfl

end EmbeddedKahler
