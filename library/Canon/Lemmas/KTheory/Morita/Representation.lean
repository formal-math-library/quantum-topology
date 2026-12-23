/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing.MoritaEquivalence
import Canon.Lemmas.KTheory.FHT.PushforwardUnique
import Canon.Lemmas.KTheory.FHT.TwistedRepresentation

/-!
# Stabilisations and representations

A stabilisation of a bundle of algebras of compact operators is its tensor product with the compact
operators of a unitary representation of the group.

## Main results

* `KTheory.CompactOperatorBundle.nonempty_stabilization_iff`: the comparison.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H H₁ P P₁ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P₁] [MulAction G P₁]

/-- **A stabilisation is a tensor product with the compact operators of a representation**: a bundle
`ρ` is a stabilisation of `σ` exactly if there is a continuous unitary representation `π` of the
group on a Hilbert space `K`, not zero, such that `ρ` is the tensor product of `σ` with the algebra
of the compact operators on `K`, on which the group acts by conjugation with `π`. -/
theorem nonempty_stabilization_iff {σ : CompactOperatorBundle G X H₁ P₁}
    {ρ : CompactOperatorBundle G X H P} :
    Nonempty (Stabilization σ ρ) ↔
      ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (_ : Nontrivial K) (π : G →* unitary (K →L[ℂ] K)) (R : Type) (_ : TopologicalSpace R)
        (_ : MulAction G R) (A : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K R)
        (r : R), (∀ v : K, Continuous fun g => (π g : K →L[ℂ] K) v) ∧
          (∀ g : G, g • r = A.act r (π g)) ∧ Nonempty (Pairing σ A ρ EquivariantMap.fst) := by
  constructor
  · rintro ⟨s⟩
    obtain ⟨p, π, -, -, hπ, hp, -⟩ := s.isRepresentationClass_unit.isSplitRepresentationClass_one
    exact ⟨s.Space, _, _, inferInstance, inferInstance, π, s.Frames, _, _, s.point, p, hπ, hp,
      ⟨s.pairing⟩⟩
  · rintro ⟨K, _, _, _, _, π, R, _, _, A, r, hπ, hr, ⟨μ⟩⟩
    obtain ⟨c, hc⟩ := exists_isSplitRepresentationClass hπ hr
      (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) continuous_const
    obtain ⟨p, -, W, -, -, -, hW⟩ :=
      IsSplitRepresentationClass.exists_isRepresentationClass (c := ⟨c, hc.augmentation_eq_zero⟩) hc
    exact ⟨{ Space := K
             Frames := R
             point := A
             frame := p
             character := W
             unit := _
             isRepresentationClass_unit := hW
             pairing := μ }⟩

end KTheory.CompactOperatorBundle

end
