/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.FreedHopkinsTeleman
import Canon.Lemmas.KTheory.FHT.TorusCharacter

/-!
# The points of a maximal torus where the Verlinde ring is evaluated

The Verlinde ring of level `k` is evaluated at the weights `σ` of level `k`, where a weight `μ` has
the value `exp (2 π i ⟨μ, σ + ρ⟩ / (k + h^∨))`.  These are the values of the characters of a simply
connected compact group at one point of its maximal torus.

## Main definitions

* `FurtherProofs.PushForward.IsLevelPoint`: the point of the torus.
-/

noncomputable section

open KTheory KTheory.ConjugationTwisting LieAlgebra.IsKilling QuantumGroup
open scoped Matrix.Norms.L2Operator

namespace FurtherProofs.PushForward

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L]
  (φ : L →ₗ[ℂ] Matrix n n ℂ) (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {J : Type*} [Fintype J]
  {I : J → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] (C : ∀ j, CartanDatum (I j))
  (e : (Σ j, I j) ≃ ↥b.support)

/-- The element `t` of the maximal torus is `exp (2 π i (σ + ρ) / (k + h^∨))`, in each simple factor: its
characters are the exponentials of the Verlinde ring of level `k`. -/
def IsLevelPoint (k : J → ℕ) (σ : ∀ j, I j → ℤ) (t : G) : Prop :=
  ∃ y : (Σ j, I j) → ℝ, toMatrix G t = NormedSpace.exp (∑ x, y x •
      ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H))) ∧
    ∀ μ : ∀ j, I j → ℤ, (weightExp (fun p : Σ j, I j => μ p.1 p.2) y : ℂ) =
      ∏ j, Verlinde.torusCharacter (C j) (k j) (μ j) (σ j)

end FurtherProofs.PushForward
