/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Twisting.Exists
import Canon.Lemmas.KTheory.Transgression.TransgressedTwisting

/-!
# Every level is the level of a twisting

## Main results

* `Supplements.exists_isTransgressedTwisting`: twistings transgressed from given levels.
-/

open KTheory KTheory.ConjugationTwisting LieAlgebra.IsKilling QuantumGroup
open scoped Matrix.Norms.L2Operator

namespace Supplements

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {J : Type} [Fintype J]
  {I : J → Type} [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)} {e : (Σ j, I j) ≃ ↥b.support}

/-- **There is a twisting transgressed from every level.** -/
theorem exists_isTransgressedTwisting (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) (k : J → ℤ) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : Nontrivial K) (P : Type) (_ : TopologicalSpace P) (_ : MulAction G P)
      (τ : CompactOperatorBundle G (Conjugation G) K P), IsTransgressedTwisting φ H C e τ k := by
  classical
  obtain ⟨K, i₁, i₂, i₃, i₄, P, i₅, i₆, τ, -, -, hτ⟩ := exists_twisting_hasLevel h hG k
  exact ⟨K, i₁, i₂, i₃, i₄, P, i₅, i₆, τ,
    (isTransgressedTwisting_iff_hasLevel hG h.toIsFactorDecomposition h.coroot_mem).2 hτ⟩

end Supplements
