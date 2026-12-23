/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.CircleRestriction
import Canon.Lemmas.KTheory.Transgression.TransgressedLevel

/-!
# The coordinates of a level

Every class in `H⁴(BG; ℤ)` of a compact, simply connected group has coordinates.

## Main results

* `Supplements.exists_hasLevelCoordinates`: the coordinates.
* `Supplements.hasLevel_unique`: a twisting has at most one level.
-/

open AlgebraicTopology CategoryTheory KTheory KTheory.ConjugationTwisting LieAlgebra.IsKilling
  QuantumGroup TopGSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Supplements

/-- A one-parameter subgroup of period one is a homomorphism of the circle. -/
theorem exists_circleHom {G : Type*} [Group G] (c : Multiplicative ℝ →* G) (h : c (.ofAdd 1) = 1) :
    ∃ σ : Circle →* G, ∀ s : ℝ, σ (Circle.exp (2 * Real.pi * s)) = c (.ofAdd s) := by
  let f : Multiplicative ℝ →* Circle :=
    { toFun s := Circle.exp (2 * Real.pi * s.toAdd)
      map_one' := by simp
      map_mul' s t := by rw [toAdd_mul, mul_add, Circle.exp_add] }
  have hf : Function.Surjective f := fun z => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    exact ⟨.ofAdd (s / (2 * Real.pi)), congrArg Circle.exp (mul_div_cancel₀ s (by positivity))⟩
  have hk : f.ker ≤ c.ker := fun s hs => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((MonoidHom.mem_ker.1 hs).trans Circle.exp_zero.symm)
    have hs' : s = .ofAdd (1 : ℝ) ^ m := by
      have h2 : s.toAdd = m := mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) (by rw [hm]; ring)
      rw [← ofAdd_zsmul, zsmul_one, ← h2]
      rfl
    rw [MonoidHom.mem_ker, hs', map_zpow, h, one_zpow]
  exact ⟨f.liftOfSurjective hf ⟨c, hk⟩,
    fun s => f.liftOfRightInverse_comp_apply _ _ ⟨c, hk⟩ (.ofAdd s)⟩

section Level

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {J : Type} [Fintype J]
  {I : J → Type} [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)} {e : (Σ j, I j) ≃ ↥b.support}

open Classical in
/-- **The circle of the coroot of the highest root** of each factor. -/
theorem exists_highestCircle (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (hC : IsFactorDecomposition H b C e)
    (hT : ∀ x, (2 * Real.pi * Complex.I : ℂ) •
      φ ((rootSystem H).coroot (e x : H.root) : H) ∈ Gauge.lieAlgebra (matrixSubmonoid G)) (j : J) :
    ∃ σ : Circle →* G, ∀ t : ℝ,
      toMatrix G (σ (Circle.exp t)) = NormedSpace.exp ((t * Complex.I : ℂ) •
        φ (∑ i, ((C j).comark i : ℂ) • (rootSystem H).coroot (e ⟨j, i⟩ : H.root) : H)) := by
  obtain ⟨B, θ, hB, hpt⟩ := IsAdaptedDecomposition.exists_isFactorFrame ⟨hC, hT⟩ hG
  have hF := hB.toIsCompactFrame
  have ha : ∀ y, toMatrix G (hF.torusElement y) = NormedSpace.exp (∑ x, y x •
      ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H))) := fun y =>
    (hF.toMatrix_torusElement y).trans (hpt y)
  let m : (Σ j, I j) → ℤ := ∑ i, ((C j).comark i : ℤ) • Pi.single ⟨j, i⟩ 1
  let c : Multiplicative ℝ →* G :=
    { toFun s := hF.torusElement fun x => s.toAdd * m x
      map_one' := by simpa using hF.torusElement_intCast 0
      map_mul' s t := by
        rw [← hF.torusElement_add]
        exact congrArg _ (funext fun x => add_mul _ _ _) }
  obtain ⟨σ, hσ⟩ := exists_circleHom c (by simpa [c] using hF.torusElement_intCast m)
  refine ⟨σ, fun t => ?_⟩
  have h := hσ (t / (2 * Real.pi))
  rw [mul_div_cancel₀ t (by positivity)] at h
  rw [h]
  refine (exp_highestCoroot ha j (t / (2 * Real.pi))).trans ?_
  congr 2
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- **Every level has coordinates.** -/
theorem exists_hasLevelCoordinates (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (hC : IsFactorDecomposition H b C e)
    (hT : ∀ x, (2 * Real.pi * Complex.I : ℂ) •
      φ ((rootSystem H).coroot (e x : H.root) : H) ∈ Gauge.lieAlgebra (matrixSubmonoid G))
    {EG : TopGSpace G} (hEG : IsUniversalFree G EG)
    (lam : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ 4) :
    ∃ k, HasLevelCoordinates φ H C e EG lam k := by
  have := hEG.2
  choose σ hσ using exists_highestCircle hG hC hT
  choose k hk using fun j => exists_isCircleLevel (continuous_of_toMatrix_exp (hσ j)) lam
  exact ⟨k, hG, hC, hEG, fun j => ⟨σ j, hσ j, hk j⟩⟩

/-- A twisting has at most one level. -/
theorem hasLevel_unique {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
    {τ : CompactOperatorBundle G (Conjugation G) K P} {k k' : J → ℤ} (h : HasLevel φ H C e τ k)
    (h' : HasLevel φ H C e τ k') : k = k' := by
  have hd := h.isFactorDecomposition
  obtain ⟨a, ha, -, -, hk⟩ := h.exists_monodromy
  obtain ⟨a', ha', -, -, hk'⟩ := h'.exists_monodromy
  obtain rfl : a = a' := funext fun y => toMatrix_injective ((ha y).trans (ha' y).symm)
  funext j
  obtain ⟨i⟩ := (hd.isIndecomposable j).1
  obtain ⟨ℓ, hℓ, -, hm⟩ := hk j i
  obtain ⟨ℓ', hℓ', -, hm'⟩ := hk' j i
  have he := congrFun (hm.unique hm') ⟨j, i⟩
  have hn := ((C j).rootNorm_pos_of_mem_roots
    ((hd.isFiniteType j).isGreatest_highestRoot (hd.isIndecomposable j)).1).ne'
  have hn' : ((C j).rootNorm (C j).highestRoot : ℝ) ≠ 0 := by exact_mod_cast hn
  have hd' : ((C j).d i : ℝ) ≠ 0 := by exact_mod_cast ((C j).d_pos i).ne'
  rw [hℓ, hℓ', (C j).cartan_diag] at he
  push_cast at he
  field_simp at he
  exact_mod_cast he

end Level

end Supplements
