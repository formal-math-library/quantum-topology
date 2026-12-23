/-
Biholomorphic maps and holomorphic functions.
-/
import Canon.FurtherTheory.BiholomorphicMap
import Canon.Lemmas.FurtherTheory.HolomorphicPoints

/-!
# Biholomorphic maps and holomorphic functions

A bijection of complex points is biholomorphic exactly when composing with it identifies the
holomorphic functions on both sides.

## Main result

* `FurtherTheory.isBiholomorphic_iff_comp_mem`
-/

open Algebra

namespace FurtherTheory

variable {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- A bijection of complex points is biholomorphic exactly when a function on the target is
holomorphic if and only if its composite with the bijection is. -/
theorem isBiholomorphic_iff_comp_mem {φ : (A →ₐ[ℂ] ℂ) ≃ (B →ₐ[ℂ] ℂ)} :
    IsBiholomorphic φ ↔
      ∀ f : (B →ₐ[ℂ] ℂ) → ℂ, f ∈ holomorphicFunctions B ↔ f ∘ φ ∈ holomorphicFunctions A := by
  refine ⟨fun h f => ⟨HolomorphicPoints.comp_mem h.1, fun hf => ?_⟩,
    fun h => ⟨fun b => (h _).1 (toHolomorphic B b).2, fun a => (h _).2 ?_⟩⟩
  · have h' := HolomorphicPoints.comp_mem h.2 hf
    rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at h'
  · convert (toHolomorphic A a).2 using 1
    exact funext fun χ => congrArg (· a) (φ.symm_apply_apply χ)

end FurtherTheory
