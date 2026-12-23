/-
Two copies of the observables of a lattice system.
-/
import Canon.Quantum.Lattice.QuasiLocal

/-!
# Two copies of the observables

The local observables of a lattice system embed along the diagonal into two copies of an algebra.
The exchange of the copies moves none of them.

* `FurtherTheorems.SpectralFlow.diagonal`: the embeddings.
* `FurtherTheorems.SpectralFlow.exchange`: the exchange.
-/

open Quantum.Lattice

noncomputable section

namespace FurtherTheorems.SpectralFlow

variable {Γ : Type*} [DecidableEq Γ] {d : Γ → ℕ} {A : Type*} [CStarAlgebra A]

/-- The embeddings into two copies of an algebra, along the diagonal. -/
def diagonal (ι : ∀ X : Finset Γ, VolumeOp d X →⋆ₐ[ℂ] A) (X : Finset Γ) :
    VolumeOp d X →⋆ₐ[ℂ] A × A :=
  (ι X).prod (ι X)

/-- The exchange of two copies of an algebra. -/
def exchange : A × A ≃⋆ₐ[ℂ] A × A where
  toFun := Prod.swap
  invFun := Prod.swap
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

/-- The exchange moves the elements off the diagonal. -/
theorem exchange_ne_refl [Nontrivial A] : exchange ≠ .refl ℂ (A × A) := fun h =>
  one_ne_zero (α := A) (congrArg (fun φ : A × A ≃⋆ₐ[ℂ] A × A => (φ (0, 1)).1) h)

end FurtherTheorems.SpectralFlow
