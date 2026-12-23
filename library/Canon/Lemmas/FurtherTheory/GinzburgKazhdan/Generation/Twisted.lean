/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Koszul
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Primitive

/-!
# Maps equivariant for a parabolic subalgebra up to a character

Let `θ` and `κ` be an element of a Cartan subalgebra and a linear form on it.  A linear map from a
space `X` with operators `τ z` to a module is twisted if it is equivariant for the parabolic
subalgebra of `θ` up to the form `cartanForm κ`.

## Main definitions

* `IsTwisted θ κ τ φ`.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module LieAlgebra LieAlgebra.IsKilling

namespace FurtherTheory.GinzburgKazhdan.Generation

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (θ : H) (κ : Dual K H) {X : Type*} [AddCommGroup X] [Module K X] (τ : L → Module.End K X)
  {A : Type*} [AddCommGroup A] [Module K A] [LieRingModule L A]

/-- A linear map equivariant for the parabolic subalgebra of `θ` up to the character `κ`. -/
def IsTwisted (φ : X →ₗ[K] A) : Prop :=
  ∀ z ∈ parabolic (K := K) (θ : L), ∀ x, ⁅z, φ x⁆ = φ (τ z x) + cartanForm κ z • φ x

end FurtherTheory.GinzburgKazhdan.Generation
