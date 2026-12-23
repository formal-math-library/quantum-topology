/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Existence
import Canon.Lemmas.KTheory.FHT.Twisting.FormMonodromy

/-!
# Twistings of every level

For a decomposition into simple factors and any integers there is a twisting of the group acting
on itself by conjugation with these levels, on a separable Hilbert space of infinite dimension.

## Main results

* `KTheory.ConjugationTwisting.exists_twisting_hasLevel`: a twisting with given levels.
-/

noncomputable section

open Module LieAlgebra LieAlgebra.IsKilling QuantumGroup KTheory KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {J : Type} [Fintype J]
  [DecidableEq J] {I : J → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  {C : ∀ j, CartanDatum (I j)} {e : (Σ j, I j) ≃ ↥b.support}

/-- **There is a twisting of every level.** -/
theorem exists_twisting_hasLevel (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) (ℓ : J → ℤ) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : Nontrivial K) (P : Type) (_ : TopologicalSpace P) (_ : MulAction G P)
      (τ : CompactOperatorBundle G (Conjugation G) K P),
      TopologicalSpace.SeparableSpace K ∧ ¬ FiniteDimensional ℂ K ∧
        HasLevel φ H C e τ ℓ := by
  obtain ⟨B, σ, F, hB, hsymm, hint, hroot, hlevel⟩ := exists_levelForm_hasLevel h hG ℓ
  have hF := hB.toIsCompactFrame
  obtain ⟨K, i₁, i₂, i₃, i₄, P, i₅, i₆, τ, hsep, hdim, hmono⟩ :=
    hF.exists_twisting_monodromy hsymm hint hroot
  exact ⟨K, i₁, i₂, i₃, i₄, P, i₅, i₆, τ, hsep, hdim,
    hlevel K P τ hF.torusElement hF.toMatrix_torusElement hmono⟩

end KTheory.ConjugationTwisting
