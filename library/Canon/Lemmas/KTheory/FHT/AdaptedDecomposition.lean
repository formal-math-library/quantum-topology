/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.FreedHopkinsTeleman

/-!
# Simple factors adapted to a compact group

The simple factors for a Cartan subalgebra whose coroots give a torus inside a group of unitary
matrices.

## Main results

* `KTheory.ConjugationTwisting.IsAdaptedDecomposition`: the predicate used by the proofs.
-/

noncomputable section

open Module LieAlgebra.IsKilling QuantumGroup
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] (G : Subgroup (Matrix.unitaryGroup n ℂ))
  (φ : L →ₗ[ℂ] Matrix n n ℂ) (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L]

/-- A decomposition into simple factors together with the adaptation of the Cartan subalgebra to
the group: `2 π i φ (α^∨)` is in the Lie algebra of `G` for each simple root `α`. -/
structure IsAdaptedDecomposition {J : Type*} {I : J → Type*} [∀ j, Fintype (I j)]
    (b : (rootSystem H).Base) (C : ∀ j, CartanDatum (I j)) (e : (Σ j, I j) ≃ ↥b.support) :
    Prop extends IsFactorDecomposition H b C e where
  /-- The coroots are in `i` times the Lie algebra of the group. -/
  coroot_mem : ∀ x, (2 * Real.pi * Complex.I : ℂ) •
    φ ((rootSystem H).coroot (e x : H.root) : H) ∈ Gauge.lieAlgebra (matrixSubmonoid G)

end KTheory.ConjugationTwisting
