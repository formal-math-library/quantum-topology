/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.FrameSection
import Canon.Lemmas.KTheory.FHT.Trivialisation.FrameSection

/-!
# A section of frames near the unit exists

A twisting of a compact, simply connected group with a level that is nowhere zero and a
multiplication has a section of frames near the unit, on a ball on which the exponential is
injective.

## Main results

* `KTheory.MultiplicationIso.exists_isFrameSection`: the section.
-/

open Set Metric QuantumGroup LieAlgebra.IsKilling Module
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory.MultiplicationIso

open ConjugationTwisting

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P}

/-- **A section of frames near the unit exists**, on a ball on which the exponential is
injective, for a multiplication and a level that is nowhere zero. -/
theorem exists_isFrameSection {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) {H : LieSubalgebra ℂ L}
    [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base}
    {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)}
    {e : (Σ j, I j) ≃ ↥b.support} (h : IsAdaptedDecomposition G φ H b C e) {k : J → ℤ}
    (hk : ∀ j, k j ≠ 0) (hlev : HasLevel φ H C e τ k) (μ : MultiplicationIso τ) :
    ∃ (r : ℝ) (p : P) (π : G →* unitary (K →L[ℂ] K)) (s : lieSubmodule G → P),
      0 < r ∧ (∀ v, Continuous fun g => (π g : K →L[ℂ] K) v) ∧
      InjOn (expGroup : lieSubmodule G → G) (ball 0 r) ∧ IsFrameSection τ r p π s := by
  have := simplyConnectedSpace_group hG.simplyConnectedSpace
  have := locallyPathConnectedSpace_group (G := G)
  obtain ⟨p, hp⟩ := τ.surjective_proj (Conjugation.mk 1)
  obtain ⟨π, hπc, hπ⟩ := τ.exists_splitting p fun g => by
    rw [hp]
    show Conjugation.mk (g * 1 * g⁻¹) = Conjugation.mk 1
    rw [mul_one, mul_inv_cancel]
  obtain ⟨δ, hδ, s, hs, hsp, hs0, hseq⟩ :=
    exists_frameSection_of_hasLevel hG h hk hlev μ hp hπc hπ
  obtain ⟨r₀, hr₀, hinj⟩ := exists_injOn_expGroup_ball (G := G)
  have hlt : ∀ X : lieSubmodule G, ‖X‖ < min δ r₀ → ‖X‖ < δ := fun X hX =>
    hX.trans_le (min_le_left _ _)
  exact ⟨min δ r₀, p, π, fun X => s (adjointPoint X), lt_min hδ hr₀, hπc,
    hinj.mono (ball_subset_ball (min_le_right _ _)),
    ⟨hs.comp
      (continuous_id : Continuous (adjointPoint : lieSubmodule G → AdjointSpace G)).continuousOn
      fun X hX => hlt X (mem_ball_zero_iff.1 hX),
    fun X hX => hsp (adjointPoint X) (hlt X hX), hs0, hπ,
    fun g X hX => hseq g (adjointPoint X) (hlt X hX)⟩⟩

end KTheory.MultiplicationIso
