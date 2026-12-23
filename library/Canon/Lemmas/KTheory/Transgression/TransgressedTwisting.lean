/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PointSplitting
import Canon.Lemmas.KTheory.Transgression.ClassExists
import Canon.Lemmas.KTheory.Transgression.GroupFilling
import Canon.Lemmas.KTheory.Transgression.LevelEquiv
import Canon.Lemmas.KTheory.Transgression.LevelExists
import Canon.Lemmas.KTheory.Transgression.Onto
import Canon.Lemmas.Topology.GSpace.ExistsUniversalFree
import Canon.FurtherNotions.LevelTwisting

/-!
# The twistings transgressed from a level

A twisting of a compact, simply connected group is transgressed from the level that its monodromies
give.

## Main results

* `Supplements.existsUnique_isTransgressedTwisting`: each twisting has exactly one level.
* `Supplements.isTransgressedTwisting_iff_hasLevel`: the two descriptions of the level of a
  twisting.
* `Supplements.isTransgressedTwisting_iff_hasTwistingClass`: the twistings whose class is the
  transgression of a class of `H⁴(BG; ℤ)`.
-/

open AlgebraicTopology CategoryTheory KTheory KTheory.ConjugationTwisting LieAlgebra.IsKilling
  QuantumGroup TopGSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Supplements

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {J : Type} [Fintype J]
  {I : J → Type} [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)} {e : (Σ j, I j) ≃ ↥b.support}
  {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P} {k : J → ℤ}

/-- **The level of a transgressed twisting** is the one from which it is transgressed. -/
theorem IsTransgressedTwisting.hasLevel (h : IsTransgressedTwisting φ H C e τ k)
    (hT : ∀ x, (2 * Real.pi * Complex.I : ℂ) •
      φ ((rootSystem H).coroot (e x : H.root) : H) ∈ Gauge.lieAlgebra (matrixSubmonoid G)) :
    HasLevel φ H C e τ k := by
  classical
  obtain ⟨EG, hEG, lam, hlam, hτ⟩ := h
  exact hasLevel_of_hasTwistingClass hT hEG hlam hτ

variable (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
  (hC : IsFactorDecomposition H b C e)
  (hT : ∀ x, (2 * Real.pi * Complex.I : ℂ) •
    φ ((rootSystem H).coroot (e x : H.root) : H) ∈ Gauge.lieAlgebra (matrixSubmonoid G))
include hG hC hT

/-- **Each twisting is transgressed from exactly one level.** -/
theorem existsUnique_isTransgressedTwisting
    (τ : CompactOperatorBundle G (Conjugation G) K P) :
    ∃! k, IsTransgressedTwisting φ H C e τ k := by
  obtain ⟨EG, hEG⟩ := exists_isUniversalFree G
  have := simplyConnectedSpace_group hG.simplyConnectedSpace
  obtain ⟨c, hc⟩ := exists_hasTwistingClass τ hEG
  obtain ⟨lam, rfl⟩ := exists_transgression_eq hEG
    (fun k hk => fillsBoundary_of_isSimplyConnectedCompactForm G φ hG k (Nat.le_of_lt_succ hk)) c
  obtain ⟨k, hk⟩ := exists_hasLevelCoordinates hG hC hT hEG lam
  have h : IsTransgressedTwisting φ H C e τ k := ⟨EG, hEG, lam, hk, hc⟩
  exact ⟨k, h, fun _ h' => hasLevel_unique (h'.hasLevel hT) (h.hasLevel hT)⟩

/-- **The level of a twisting**, read on the maximal torus, is the one from which it is
transgressed. -/
theorem isTransgressedTwisting_iff_hasLevel :
    IsTransgressedTwisting φ H C e τ k ↔ HasLevel φ H C e τ k := by
  refine ⟨fun h => h.hasLevel hT, fun h => ?_⟩
  obtain ⟨k', h', -⟩ := existsUnique_isTransgressedTwisting hG hC hT τ
  rwa [hasLevel_unique h (h'.hasLevel hT)]

omit hG hC in
/-- **The twistings transgressed from a class of `H⁴(BG; ℤ)`**: a twisting is transgressed from the
coordinates of the level `lam` exactly when its class is the transgression of `lam`. -/
theorem isTransgressedTwisting_iff_hasTwistingClass {EG : TopGSpace G}
    {lam : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ 4}
    (h : HasLevelCoordinates φ H C e EG lam k) : IsTransgressedTwisting φ H C e τ k ↔
      HasTwistingClass τ EG (transgression EG h.isUniversalFree 3 lam) := by
  refine ⟨fun hτ => ?_, fun hτ => ⟨EG, h.isUniversalFree, lam, h, hτ⟩⟩
  have hG := h.isCompactForm
  have hC := h.isFactorDecomposition
  have hEG := h.isUniversalFree
  have := simplyConnectedSpace_group hG.simplyConnectedSpace
  obtain ⟨c, hc⟩ := exists_hasTwistingClass τ hEG
  obtain ⟨lam', rfl⟩ := exists_transgression_eq hEG
    (fun k hk => fillsBoundary_of_isSimplyConnectedCompactForm G φ hG k (Nat.le_of_lt_succ hk)) c
  obtain ⟨f, hf⟩ := exists_addEquiv_hasLevelCoordinates hG hC hT hEG
  have h' : IsTransgressedTwisting φ H C e τ (f lam') := ⟨EG, hEG, lam', (hf _ _).2 rfl, hc⟩
  have hk := (existsUnique_isTransgressedTwisting hG hC hT τ).unique hτ h'
  obtain rfl : lam = lam' := f.injective (((hf _ _).1 h).trans hk)
  exact hc

end Supplements
