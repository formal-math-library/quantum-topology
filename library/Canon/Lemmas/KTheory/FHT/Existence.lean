/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.LevelMonodromy
import Canon.Lemmas.KTheory.FHT.Normalization
import Canon.Lemmas.KTheory.FHT.Twisting.LevelForm

/-!
# The level of a twisting with the monodromy of a form

A twisting whose monodromy along each coroot loop of the torus is the pairing with that coroot in
the form of the levels has these levels, and the form exists for any levels.

## Main results

* `KTheory.ConjugationTwisting.hasLevel_of_monodromy`: the level from the form.
* `KTheory.ConjugationTwisting.exists_levelForm_hasLevel`: a form whose twistings have the level.
-/

noncomputable section

open Module LieAlgebra LieAlgebra.IsKilling QuantumGroup
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {J : Type*} [Fintype J]
  [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  {C : ∀ j, CartanDatum (I j)} {e : (Σ j, I j) ≃ ↥b.support}

/-- **The level from the monodromy of a form.** -/
theorem hasLevel_of_monodromy {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
    {τ : CompactOperatorBundle G (Conjugation G) K P} {ℓ : J → ℤ}
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) (hC : IsFactorDecomposition H b C e)
    {a : ((Σ j, I j) → ℝ) → G}
    (ha : ∀ y, toMatrix G (a y) = NormedSpace.exp (∑ x, y x •
      ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H))))
    {F : LinearMap.BilinForm ℝ ((Σ j, I j) → ℝ)}
    (hF : ∀ j i i', F (Pi.single ⟨j, i⟩ 1) (Pi.single ⟨j, i'⟩ 1) =
      ℓ j * (C j).cartan i i' * (C j).rootNorm (C j).highestRoot / (2 * (C j).d i'))
    (hF₀ : ∀ j j', j ≠ j' → ∀ i i', F (Pi.single ⟨j, i⟩ 1) (Pi.single ⟨j', i'⟩ 1) = 0)
    (hmono : ∀ q, τ.HasLoopMonodromy a (fun s => Conjugation.mk (a (Pi.single q s)))
      fun q' => F (Pi.single q 1) (Pi.single q' 1)) :
    HasLevel φ H C e τ ℓ :=
  hasLevel_of_monodromies hG hC ha fun j i => ⟨fun q' => F (Pi.single ⟨j, i⟩ 1) (Pi.single q' 1),
    hF j i, fun j' hne i' => hF₀ j j' (Ne.symm hne) i i', by
      convert hmono ⟨j, i⟩ using 4
      congr!⟩

/-- **A form whose twistings have the given levels.**  For a decomposition there is an integral
symmetric form on the coordinates of the torus, a multiple of each root at its coroot, such that
the twistings with its monodromy have the levels `ℓ`. -/
theorem exists_levelForm_hasLevel (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) (ℓ : J → ℤ) :
    ∃ (B : LieAlgebra.Basis (Σ j, I j) H) (σ : L →ₛₗ[starRingEnd ℂ] L)
      (F : LinearMap.BilinForm ℝ ((Σ j, I j) → ℝ)),
      LieStrata.IsFactorFrame (matrixSubmonoid G) φ C B σ ∧
      (∀ x y, F x y = F y x) ∧
      (∀ x y, LieStrata.IsIntegral x → LieStrata.IsIntegral y → ∃ z : ℤ, F x y = z) ∧
      (∀ α ∈ LieStrata.rootForms B, ∃ q : ℤ, ∀ x,
        F x (LieStrata.corootOf B σ α) = q * α x) ∧
      ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
        (P : Type) [TopologicalSpace P] [MulAction G P]
        (τ : CompactOperatorBundle G (Conjugation G) K P) (a : ((Σ j, I j) → ℝ) → G),
        (∀ y, toMatrix G (a y) = LieStrata.torusPoint B φ y) →
        (∀ q, τ.HasLoopMonodromy a (fun s => Conjugation.mk (a (Pi.single q s)))
          fun q' => F (Pi.single q 1) (Pi.single q' 1)) →
        HasLevel φ H C e τ ℓ := by
  obtain ⟨B, σ, hB, hpt⟩ := h.exists_isFactorFrame hG
  obtain ⟨F, hsymm, hint, hroot, hsame, hother⟩ := hB.exists_levelForm ℓ
  exact ⟨B, σ, F, hB, hsymm, hint, hroot, fun K _ _ _ _ P _ _ τ a ha hmono =>
    hasLevel_of_monodromy hG h.toIsFactorDecomposition (fun y => (ha y).trans (hpt y)) hsame hother
      hmono⟩

end KTheory.ConjugationTwisting
