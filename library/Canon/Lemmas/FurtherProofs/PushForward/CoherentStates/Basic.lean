/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.BottMap
import Canon.Lemmas.WittenVolume.MatrixAverage

/-!
# Coherent states of a compact group

A highest weight vector `v` of length one of an irreducible representation of a compact group has
powers `v^N` in the irreducible representations `V_N` of the multiples of the weight, and the
product of `v^N` with `g v^N` is the power `Δ(g)^N`.  This file has the structure of such data, in
the form that quantisation uses: irreducible matrix representations with a vector and a covector.

## Main definitions

* `KTheory.CoherentStates`: coherent states.
* `KTheory.CoherentStates.repClass`: the classes of their representations.
* `KTheory.CoherentStates.GeneratesUnit`: these classes generate the unit ideal.
-/

noncomputable section

open Matrix
open scoped ComplexConjugate

namespace KTheory

/-- **Coherent states** of a group: irreducible representations `V_N` with a vector and a covector
whose matrix coefficient is the power `N` of a function `Δ` of absolute value at most one, with
`Δ(g⁻¹)` the conjugate of `Δ(g)`, and of dimensions that grow at most like a power of `N`. -/
structure CoherentStates (K : Type*) [Group K] [TopologicalSpace K] where
  /-- The dimensions. -/
  dim : ℕ → ℕ
  /-- The representations. -/
  rep : ∀ N, K →* Matrix (Fin (dim N)) (Fin (dim N)) ℂ
  /-- They are continuous and irreducible. -/
  irreducible : ∀ N, WittenVolume.MatrixIrrep (rep N)
  /-- The vectors. -/
  state : ∀ N, Fin (dim N) → ℂ
  /-- The covectors. -/
  costate : ∀ N, Fin (dim N) → ℂ
  /-- The matrix coefficient in degree one. -/
  overlap : K → ℂ
  /-- It is one at the unit. -/
  overlap_one : overlap 1 = 1
  /-- It goes to its conjugate under the inverse. -/
  overlap_inv : ∀ g, overlap g⁻¹ = conj (overlap g)
  /-- Its absolute value is at most one. -/
  norm_overlap_le : ∀ g, ‖overlap g‖ ≤ 1
  /-- The matrix coefficients are its powers. -/
  costate_dotProduct : ∀ N g, costate N ⬝ᵥ rep N g *ᵥ state N = overlap g ^ N
  /-- A bound for the growth of the dimensions. -/
  growth : ℝ
  /-- The dimensions grow at most like a power. -/
  dim_le : ∀ N, (dim N : ℝ) ≤ growth * dim (N / 2)

namespace CoherentStates

variable {K : Type*} [Group K] [TopologicalSpace K] (C : CoherentStates K)

/-- The class of the representation in degree `N`. -/
def repClass (N : ℕ) : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ)) :=
  idemClass 1 (C.rep N) (C.irreducible N).continuous 1 IsIdempotentElem.one intertwines_one

/-- From each degree on, the representations generate the unit ideal of the representation
ring. -/
def GeneratesUnit : Prop :=
  ∀ M, ∃ (s : Finset ℕ) (a : ℕ → equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))),
    ∑ j ∈ s, k0Product (isCommutingPair_scalars (1 : K →* (ℂ →ₐ[ℂ] ℂ))) (a j)
        (C.repClass (M + j)) =
      idemClass (1 : K →* (ℂ →ₐ[ℂ] ℂ)) (1 : K →* Matrix (Fin 1) (Fin 1) ℂ) continuous_const 1
        IsIdempotentElem.one intertwines_one

end CoherentStates

end KTheory

end
