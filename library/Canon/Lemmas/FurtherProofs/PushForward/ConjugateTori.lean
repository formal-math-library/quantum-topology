/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.GroupChart
import Canon.Lemmas.KTheory.FHT.LevelMonodromy
import Canon.Lemmas.Lie.CompactStrata.Exists
import Canon.Lemmas.FurtherProofs.PushForward.ConjugateFrames

/-!
# The level of a twisting does not depend on the torus

The maximal tori of a simply connected compact group, with their simple roots, are conjugate.
Conjugation moves the coroot loops of one torus to those of the other and splittings of a twisting
along them to splittings with the same representations, so the levels agree.

## Main results

* `KTheory.ConjugationTwisting.exists_conj_coroot`: the simple coroots are conjugate.
* `KTheory.CompactOperatorBundle.HasLoopMonodromy.conj`: the monodromy along a conjugate loop.
* `KTheory.ConjugationTwisting.HasLevel.conj`: the level for a conjugate torus.
-/

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace KTheory.CompactOperatorBundle

variable {G X H P ι : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}
  {a a' : (ι → ℝ) → G} {γ γ' : ℝ → X}

/-- A splitting moved by an element of the group. -/
def LoopSplitting.conj (S : LoopSplitting τ a γ) (g : G) (ha : ∀ y, a' y = g * a y * g⁻¹)
    (hγ : ∀ s, γ' s = g • γ s) : LoopSplitting τ a' γ' where
  frame s := g • S.frame s
  continuous_frame := (τ.continuous_smul.comp (Continuous.prodMk_right g)).comp_continuousOn
    S.continuous_frame
  proj_frame s hs := by rw [τ.proj_smul, S.proj_frame s hs, hγ]
  rep := S.rep
  continuous_rep := S.continuous_rep
  rep_add := S.rep_add
  rep_int := S.rep_int
  smul_frame s hs y := by
    rw [ha, ← mul_smul, inv_mul_cancel_right, mul_smul, S.smul_frame s hs, τ.smul_act]

variable [Fintype ι] {ℓ : ι → ℝ}

/-- **The monodromy of a twisting along a conjugate loop** is the same. -/
theorem HasLoopMonodromy.conj (h : τ.HasLoopMonodromy a γ ℓ) (g : G)
    (ha : ∀ y, a' y = g * a y * g⁻¹) (hγ : ∀ s, γ' s = g • γ s) : τ.HasLoopMonodromy a' γ' ℓ := by
  obtain ⟨h1, ⟨S⟩, hS⟩ := h
  refine ⟨by rw [hγ, hγ, h1], ⟨S.conj g ha hγ⟩, fun S' w hw y => ?_⟩
  refine hS (S'.conj g⁻¹ (fun y => ?_) fun s => ?_) w ?_ y
  · rw [ha]
    group
  · rw [hγ, inv_smul_smul]
  · change g⁻¹ • S'.frame 1 = τ.act (g⁻¹ • S'.frame 0) w
    rw [hw, τ.smul_act]

end KTheory.CompactOperatorBundle

namespace KTheory.ConjugationTwisting

open LieAlgebra.IsKilling QuantumGroup LieStrata

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}
  {H H' : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]
  [H'.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H' L]

/-- **The maximal tori of a compact group with their simple roots are conjugate.** -/
theorem exists_conj_coroot (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (b : (rootSystem H).Base) (b' : (rootSystem H').Base)
    (hb : ∀ a ∈ b.support, (2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot a : H) ∈
      Gauge.lieAlgebra (matrixSubmonoid G))
    (hb' : ∀ a ∈ b'.support, (2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H').coroot a : H') ∈
      Gauge.lieAlgebra (matrixSubmonoid G)) :
    ∃ (u : G) (f : b.support ≃ b'.support),
      (∀ a : b.support, φ ((rootSystem H').coroot (f a : H'.root) : H') =
        toMatrix G u * φ ((rootSystem H).coroot (a : H.root) : H) * star (toMatrix G u)) ∧
      ∀ a a' : b.support, (rootSystem H').pairing (f a : H'.root) (f a' : H'.root) =
        (rootSystem H).pairing (a : H.root) (a' : H.root) := by
  classical
  obtain ⟨τ, hlie, hinv, hmem, hdef⟩ := exists_conjugation hG
  have hτ {x : L} (hx : (2 * Real.pi * Complex.I : ℂ) • φ x ∈
      Gauge.lieAlgebra (matrixSubmonoid G)) : τ x = -x := by
    obtain ⟨v, hv, hvφ⟩ := (hmem _).1 hx
    rw [← map_smul] at hvφ
    rw [hG.injective hvφ, LinearMap.map_smulₛₗ, map_mul, map_mul, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, neg_smul, ← smul_neg] at hv
    exact neg_eq_iff_eq_neg.1 (smul_right_injective L Complex.two_pi_I_ne_zero (by simpa using hv))
  obtain ⟨B₀, hA₀, hh₀⟩ := exists_basis_cartanMatrix_coroot b
  obtain ⟨B₀', hA₀', hh₀'⟩ := exists_basis_cartanMatrix_coroot b'
  obtain ⟨B, hA, hh, hF⟩ := exists_isCompactFrame_of_conj_h hG B₀ τ hlie hinv hmem hdef
    fun i => hτ (by rw [hh₀]; exact hb i i.2)
  obtain ⟨B', hA', hh', hF'⟩ := exists_isCompactFrame_of_conj_h hG B₀' τ hlie hinv hmem hdef
    fun i => hτ (by rw [hh₀']; exact hb' i i.2)
  obtain ⟨g, hg, f, hf, hfA⟩ := hF.exists_conj_coroot hF'
  obtain ⟨u, rfl⟩ := exists_toMatrix_eq hg
  refine ⟨u, f, fun a => ?_, fun a a' => ?_⟩
  · have h1 := hf a
    rw [hh', hh, hh₀, hh₀'] at h1
    exact h1.trans (congrArg _ (left_inv_eq_right_inv (hF.adjugate_mul hg) (toMatrix_mul_star u)))
  · have h1 := hfA a a'
    rw [hA', hA, hA₀, hA₀'] at h1
    rw [← b'.algebraMap_cartanMatrixIn_apply ℤ, ← b.algebraMap_cartanMatrixIn_apply ℤ]
    exact congrArg _ h1

variable {b : (rootSystem H).Base} {b' : (rootSystem H').Base} {J : Type*} [Fintype J]
  {I : J → Type*} [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)} {e : (Σ j, I j) ≃ ↥b.support}
  {u : G} {f : b.support ≃ b'.support}

/-- **The level does not depend on the torus.** -/
theorem HasLevel.conj {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
    {τ : CompactOperatorBundle G (Conjugation G) K P} {k : J → ℤ}
    (hf : ∀ a : b.support, φ ((rootSystem H').coroot (f a : H'.root) : H') =
      toMatrix G u * φ ((rootSystem H).coroot (a : H.root) : H) * star (toMatrix G u))
    (hC : IsFactorDecomposition H' b' C (e.trans f)) (h : HasLevel φ H C e τ k) :
    HasLevel φ H' C (e.trans f) τ k := by
  classical
  obtain ⟨a, ha, -, -, hlevel⟩ := h.exists_monodromy
  refine hasLevel_of_monodromies (a := fun y => u * a y * u⁻¹) h.isCompactForm hC (fun y => ?_)
    fun j i => ?_
  · let U : (Matrix n n ℂ)ˣ :=
      ⟨toMatrix G u, star (toMatrix G u), toMatrix_mul_star u, star_toMatrix_mul u⟩
    have h1 := Matrix.exp_units_conj U (∑ x, y x •
      ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H)))
    rw [toMatrix_mul, toMatrix_mul, ha, toMatrix_inv]
    refine h1.symm.trans (congrArg _ ?_)
    simp only [Equiv.trans_apply, hf, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc]
    rfl
  · obtain ⟨ℓ, h1, h2, h3⟩ := hlevel j i
    exact ⟨ℓ, h1, h2, h3.conj u (fun _ => rfl) fun _ => rfl⟩

end KTheory.ConjugationTwisting
