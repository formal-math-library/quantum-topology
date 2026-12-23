/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing.MoritaEquivalence
import Canon.Lemmas.KTheory.PushForward.Absorbing

/-!
# A Hilbert space for a family of Morita equivalences

## Main results

* `KTheory.CompactOperatorBundle.MoritaEquivalence.exists_absorbing`: a Hilbert space that absorbs
  those of a family of Morita equivalences.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {I : Type} {Γ X H₁ H₂ P₁ P₂ : I → Type} [∀ i, Group (Γ i)] [∀ i, TopologicalSpace (Γ i)]
  [∀ i, IsTopologicalGroup (Γ i)] [∀ i, CompactSpace (Γ i)] [∀ i, TopologicalSpace (X i)]
  [∀ i, MulAction (Γ i) (X i)] [∀ i, ContinuousSMul (Γ i) (X i)]
  [∀ i, NormedAddCommGroup (H₁ i)] [∀ i, InnerProductSpace ℂ (H₁ i)] [∀ i, CompleteSpace (H₁ i)]
  [∀ i, Nontrivial (H₁ i)] [∀ i, NormedAddCommGroup (H₂ i)] [∀ i, InnerProductSpace ℂ (H₂ i)]
  [∀ i, CompleteSpace (H₂ i)] [∀ i, Nontrivial (H₂ i)] [∀ i, TopologicalSpace (P₁ i)]
  [∀ i, MulAction (Γ i) (P₁ i)] [∀ i, TopologicalSpace (P₂ i)] [∀ i, MulAction (Γ i) (P₂ i)]
  {σ : ∀ i, CompactOperatorBundle (Γ i) (X i) (H₁ i) (P₁ i)}
  {τ : ∀ i, CompactOperatorBundle (Γ i) (X i) (H₂ i) (P₂ i)}

/-- **A Hilbert space that absorbs those of a family of Morita equivalences**, a given one and
itself. -/
theorem MoritaEquivalence.exists_absorbing (θ : ∀ i, MoritaEquivalence (σ i) (τ i)) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E] :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : Nontrivial K), ¬ FiniteDimensional ℂ K ∧
      (∃ T : E →ₗ[ℂ] K →ₗ[ℂ] K,
        (∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w') ∧
        (Submodule.span ℂ (Set.range fun q : E × K => T q.1 q.2)).topologicalClosure = ⊤) ∧
      (∀ i, ∃ T : (θ i).left.Space →ₗ[ℂ] K →ₗ[ℂ] K,
        (∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w') ∧
        (Submodule.span ℂ
          (Set.range fun q : (θ i).left.Space × K => T q.1 q.2)).topologicalClosure = ⊤) ∧
      (∀ i, ∃ T : (θ i).Fibre →ₗ[ℂ] K →ₗ[ℂ] K,
        (∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w') ∧
        (Submodule.span ℂ
          (Set.range fun q : (θ i).Fibre × K => T q.1 q.2)).topologicalClosure = ⊤) ∧
      ∃ T : K →ₗ[ℂ] K →ₗ[ℂ] K,
        (∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w') ∧
        (Submodule.span ℂ (Set.range fun q : K × K => T q.1 q.2)).topologicalClosure = ⊤ :=
  KTheory.exists_absorbing E (fun i => (θ i).left.Space) fun i => (θ i).Fibre

end KTheory.CompactOperatorBundle
