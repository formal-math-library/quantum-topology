/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveCells
import Canon.Lemmas.KTheory.FHT.Multiplication.Existence
import Canon.Lemmas.KTheory.FHT.PointSplitting
import Canon.Lemmas.KTheory.FHT.Twisting.Exists

/-!
# Multiplicative twistings of a level

The loops that define the level of a twisting are closed one-parameter families of a torus of
the group, so a multiplicative stabilisation has the same level.

## Main results

* `KTheory.ConjugationTwisting.HasLevel.exists_multiplication`: the stabilisation.
* `KTheory.ConjugationTwisting.exists_multiplicative_twisting`: every level has one.
-/

noncomputable section

open Module LieAlgebra LieAlgebra.IsKilling QuantumGroup
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {J : Type} [Fintype J]
  {I : J → Type} [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)}
  {e : (Σ j, I j) ≃ ↥b.support} {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]

/-- **Every twisting of a level gives a multiplicative one of that level**, for separable fibres of
infinite dimension. -/
theorem HasLevel.exists_multiplication [TopologicalSpace.SeparableSpace K]
    {τ : CompactOperatorBundle G (Conjugation G) K P} {ℓ : J → ℤ} (hτ : HasLevel φ H C e τ ℓ)
    (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) (hK : ¬ FiniteDimensional ℂ K) :
    ∃ (K' : Type) (_ : NormedAddCommGroup K') (_ : InnerProductSpace ℂ K') (_ : CompleteSpace K')
      (_ : Nontrivial K') (P' : Type) (_ : TopologicalSpace P') (_ : MulAction G P')
      (τ' : CompactOperatorBundle G (Conjugation G) K' P'),
      HasLevel φ H C e τ' ℓ ∧ Nonempty (MultiplicationIso τ') := by
  have := locallyPathConnectedSpace_group (G := G)
  have := simplyConnectedSpace_group hG.simplyConnectedSpace
  obtain ⟨B, σ, hB, hpt⟩ := h.exists_isFactorFrame hG
  obtain ⟨K', i₁, i₂, i₃, i₄, P', i₅, i₆, τ', hkeep, hμ⟩ := KTheory.exists_multiplication hK τ
  obtain ⟨a, ha, -, -, hloops⟩ := hτ.exists_monodromy
  have ha' : ∀ y, toMatrix G (a y) = LieStrata.torusPoint B φ y := fun y =>
    (ha y).trans (hpt y).symm
  have hac : Continuous a :=
    Topology.IsInducing.subtypeVal.continuous_iff.2 <|
      Topology.IsInducing.subtypeVal.continuous_iff.2 <|
        (LieStrata.IsCompactFrame.continuous_torusPoint (b := B) (φ := φ)).congr
          fun y => (ha' y).symm
  have hadd : ∀ y y', a (y + y') = a y * a y' := fun y y' => injective_toMatrix <| by
    rw [ha', hB.toIsCompactFrame.torusPoint_add, ← ha', ← ha']
    rfl
  have hint : ∀ m : (Σ j, I j) → ℤ, a (fun x => (m x : ℝ)) = 1 := fun m => injective_toMatrix <| by
    rw [ha', (hB.toIsCompactFrame.torusPoint_eq_one_iff _).2 fun x => ⟨m x, rfl⟩]
    rfl
  refine ⟨K', i₁, i₂, i₃, i₄, P', i₅, i₆, τ',
    hasLevel_of_monodromies hG h.toIsFactorDecomposition ha fun j i => ?_, hμ⟩
  obtain ⟨m, hm, hm₀, hmono⟩ := hloops j i
  exact ⟨m, hm, hm₀, hkeep _ a _ m hac hadd hint hmono⟩

omit [TopologicalSpace P] [MulAction G P] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Nontrivial K] in
/-- **There is a multiplicative twisting of every level.** -/
theorem exists_multiplicative_twisting {L : Type} [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}
    {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]
    {b : (rootSystem H).Base} {e : (Σ j, I j) ≃ ↥b.support}
    (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) (ℓ : J → ℤ) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : Nontrivial K) (P : Type) (_ : TopologicalSpace P) (_ : MulAction G P)
      (τ : CompactOperatorBundle G (Conjugation G) K P),
      HasLevel φ H C e τ ℓ ∧ Nonempty (MultiplicationIso τ) := by
  classical
  obtain ⟨K, _, _, _, _, P, _, _, τ, _, hK, hτ⟩ := exists_twisting_hasLevel h hG ℓ
  exact hτ.exists_multiplication h hG hK

end KTheory.ConjugationTwisting
