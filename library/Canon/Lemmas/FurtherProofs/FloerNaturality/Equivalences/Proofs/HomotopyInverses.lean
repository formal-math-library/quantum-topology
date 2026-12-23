/-
Chain maps with an inverse up to equivariant homotopy.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.LowTop

/-!
# Homotopy inverses

A chain map has an inverse up to homotopy when it is bijective, when it is homotopic to one that
has, and when it has inverses on both sides, for instance from composites on both sides that have
inverses.

## Main definitions

* `FurtherProofs.FloerNaturality.HasHomotopyInverse`: the chain map has a homotopy inverse.
* `FurtherProofs.FloerNaturality.HasLeftInverse`,
  `FurtherProofs.FloerNaturality.HasRightInverse`: it has one on one side.

## Main results

* `FurtherProofs.FloerNaturality.HasHomotopyInverse.of_left_right`: inverses on both sides.
-/

open FloerAnalysis

namespace FurtherProofs.FloerNaturality

variable {R M M' M'' N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] [AddCommGroup M''] [Module R M''] [AddCommGroup N] [Module R N]
  {U δ : Module.End R M} {U' δ' : Module.End R M'} {U'' δ'' : Module.End R M''}
  {V ε : Module.End R N} {φ ψ : M →ₗ[R] M'}

/-- The chain map has an inverse up to equivariant homotopy. -/
def HasHomotopyInverse (U δ : Module.End R M) (U' δ' : Module.End R M') (φ : M →ₗ[R] M') : Prop :=
  ∃ ψ, IsEquivariantHomotopyInverse U δ U' δ' φ ψ

/-- The chain map has an inverse after it up to equivariant homotopy. -/
def HasLeftInverse (U δ : Module.End R M) (U' δ' : Module.End R M') (φ : M →ₗ[R] M') : Prop :=
  ∃ ψ, IsEquivariantChainMap U' δ' U δ ψ ∧ AreEquivariantlyHomotopic U δ U δ (ψ ∘ₗ φ) LinearMap.id

/-- The chain map has an inverse before it up to equivariant homotopy. -/
def HasRightInverse (U δ : Module.End R M) (U' δ' : Module.End R M') (φ : M →ₗ[R] M') : Prop :=
  ∃ ψ, IsEquivariantChainMap U' δ' U δ ψ ∧
    AreEquivariantlyHomotopic U' δ' U' δ' (φ ∘ₗ ψ) LinearMap.id

/-- A map whose composite with a further map has an inverse has one on the left. -/
theorem HasLeftInverse.of_comp {ξ : M' →ₗ[R] M''} {e : M →ₗ[R] M''}
    (hξ : IsEquivariantChainMap U' δ' U'' δ'' ξ) (he : HasHomotopyInverse U δ U'' δ'' e)
    (h : AreEquivariantlyHomotopic U δ U'' δ'' (ξ ∘ₗ φ) e) : HasLeftInverse U δ U' δ' φ := by
  obtain ⟨k, -, hk, hke, -⟩ := he
  exact ⟨k ∘ₗ ξ, hk.comp hξ, (h.comp_left hk).trans hke⟩

/-- A map whose composite with a map before it has an inverse has one on the right. -/
theorem HasRightInverse.of_comp {ω : N →ₗ[R] M} {e : N →ₗ[R] M'}
    (hω : IsEquivariantChainMap V ε U δ ω) (he : HasHomotopyInverse V ε U' δ' e)
    (h : AreEquivariantlyHomotopic V ε U' δ' (φ ∘ₗ ω) e) : HasRightInverse U δ U' δ' φ := by
  obtain ⟨k, -, hk, -, hke⟩ := he
  exact ⟨ω ∘ₗ k, hω.comp hk, (h.comp_right hk).trans hke⟩

namespace HasHomotopyInverse

/-- Bijective chain maps have an inverse. -/
theorem of_bijective (h : IsEquivariantChainMap U δ U' δ' φ) (hφ : Function.Bijective φ) :
    HasHomotopyInverse U δ U' δ' φ := by
  refine ⟨(LinearEquiv.ofBijective φ hφ).symm.toLinearMap, h, h.symm hφ, ?_, ?_⟩
  · rw [show (LinearEquiv.ofBijective φ hφ).symm.toLinearMap ∘ₗ φ = LinearMap.id from
      LinearMap.ext (LinearEquiv.ofBijective φ hφ).symm_apply_apply]
    exact IsEquivariantChainMap.id.homotopic
  · rw [show φ ∘ₗ (LinearEquiv.ofBijective φ hφ).symm.toLinearMap = LinearMap.id from
      LinearMap.ext (LinearEquiv.ofBijective φ hφ).apply_symm_apply]
    exact IsEquivariantChainMap.id.homotopic

/-- Maps that are homotopic to one with an inverse have one. -/
theorem of_homotopic (h : HasHomotopyInverse U δ U' δ' φ)
    (e : AreEquivariantlyHomotopic U δ U' δ' φ ψ) : HasHomotopyInverse U δ U' δ' ψ := by
  obtain ⟨χ, -, hχ, h₁, h₂⟩ := h
  exact ⟨χ, e.2.1, hχ, (e.symm.comp_left hχ).trans h₁, (e.symm.comp_right hχ).trans h₂⟩

/-- **A map with inverses on both sides** has an inverse. -/
theorem of_left_right (hφ : IsEquivariantChainMap U δ U' δ' φ) (h : HasLeftInverse U δ U' δ' φ)
    (h' : HasRightInverse U δ U' δ' φ) : HasHomotopyInverse U δ U' δ' φ := by
  obtain ⟨ψ, hψ, h₁⟩ := h
  obtain ⟨χ, hχ, h₂⟩ := h'
  exact ⟨ψ, hφ, hψ, h₁, ((h₂.symm.comp_left hψ).comp_left hφ).trans
    (((h₁.comp_right hχ).comp_left hφ).trans h₂)⟩

end HasHomotopyInverse

end FurtherProofs.FloerNaturality
