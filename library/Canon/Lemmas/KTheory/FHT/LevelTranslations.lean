/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.WallAction
import Canon.Lemmas.KTheory.LoopMonodromy
import Canon.Lemmas.Verlinde.AlcoveComplex.Translations
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The monodromies of a shifted level as translations of the weights

The monodromies of a level along the simple coroots are the level times the basic form, so for
levels without zero they are linearly independent, and at a shifted level every character of the
level is one on them.  So an element of the group of the weights whose antisymmetrisation lies in
the relations of these translations is a relation of the complex of the alcove.

## Main results

* `KTheory.ConjugationTwisting.HasLevel.monodromy_eq`: the values of the monodromies.
* `Verlinde.AlcoveComplex.linearIndependent_levelTranslations`: they are independent.
* `Verlinde.AlcoveComplex.mem_relations_of_antisymmetrization_mem_levelTranslations`: the
  embedding.
-/

noncomputable section

open Module LieAlgebra LieAlgebra.IsKilling QuantumGroup
open scoped Matrix.Norms.L2Operator

namespace Verlinde.AlcoveComplex

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {ℓ : (Σ j, I j) → (Σ j, I j) → ℤ}

omit [DecidableEq J] in
/-- **The translations of a nowhere zero level are independent.** -/
theorem linearIndependent_levelTranslations (hC : ∀ j, (C j).IsSimple) {k : J → ℤ}
    (hk : ∀ j, k j ≠ 0)
    (hsame : ∀ j i i', 2 * ((C j).d i' : ℤ) * ℓ ⟨j, i⟩ ⟨j, i'⟩ =
      k j * (C j).cartan i i' * (C j).rootNorm (C j).highestRoot)
    (hother : ∀ j j' i i', j ≠ j' → ℓ ⟨j, i⟩ ⟨j', i'⟩ = 0) : LinearIndependent ℤ ℓ := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  obtain ⟨j, i⟩ := p
  have hN : (C j).rootNorm (C j).highestRoot ≠ 0 :=
    ((C j).rootNorm_pos_of_mem_roots
      ((hC j).1.isGreatest_highestRoot (hC j).2.1).1).ne'
  have hrow : Matrix.vecMul (fun i => c ⟨j, i⟩) (C j).cartan = 0 := funext fun i' => by
    have h := congrFun hc ⟨j, i'⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [Fintype.sum_sigma, Finset.sum_eq_single j (fun j' _ hne => Finset.sum_eq_zero fun i _ => by
      rw [hother j' j i i' hne, mul_zero]) (by simp)] at h
    refine mul_left_cancel₀ (mul_ne_zero (hk j) hN) ?_
    have h2 := congrArg (fun z : ℤ => 2 * ((C j).d i' : ℤ) * z) h
    simp only [Finset.mul_sum, mul_zero] at h2
    rw [Pi.zero_apply, mul_zero, Matrix.vecMul, dotProduct, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h2
    linear_combination (-(c ⟨j, i⟩)) * hsame j i i'
  have hdet : (C j).cartan.det ≠ 0 := fun h0 => by
    obtain ⟨β, hβ, hβ0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hpos := (hC j).1 β hβ
    have hz : (C j).toWeight β = 0 := funext fun l => by
      rw [CartanDatum.toWeight_apply]
      exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans (congrFun hβ0 l)
    simp [CartanDatum.rootNorm, hz, CartanDatum.form] at hpos
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet hrow) i

/-- **An element whose antisymmetrisation is a combination of the differences of the
translations of the shifted level is a relation.** -/
theorem mem_relations_of_antisymmetrization_mem_levelTranslations (hC : ∀ j, (C j).IsSimple)
    {k : J → ℕ}
    (hsame : ∀ j i i', 2 * ((C j).d i' : ℤ) * ℓ ⟨j, i⟩ ⟨j, i'⟩ =
      shiftedLevelInt C k j * (C j).cartan i i' * (C j).rootNorm (C j).highestRoot)
    (hother : ∀ j j' i i', j ≠ j' → ℓ ⟨j, i⟩ ⟨j', i'⟩ = 0)
    {g : (∀ j, I j → ℤ) →₀ ℤ}
    (hg : (antisymmetrization C g).mapDomain Sigma.uncurry ∈
      translationRelations (Set.range ℓ)) :
    g ∈ relations (invariants C (shiftedLevelInt C k)) := by
  let T : Set (∀ j, I j → ℤ) := Set.range fun p j i => ℓ p ⟨j, i⟩
  refine mem_relations_of_antisymmetrization_mem hC (T := T) ?_ ?_
  · rintro _ ⟨⟨j, i⟩, rfl⟩ y
    dsimp only
    rw [show (fun j' i' => ℓ ⟨j, i⟩ ⟨j', i'⟩) = Pi.single j fun i' => ℓ ⟨j, i⟩ ⟨j, i'⟩ from
      funext fun j' => by
        rcases eq_or_ne j' j with rfl | hne
        · rw [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hne]
          exact funext fun i' => hother j j' i i' hne.symm]
    exact productCharacter_single_eq_one hC j i (fun i' => hsame j i i') y
  · let F := Finsupp.lmapDomain ℤ ℤ fun (μ : (Σ j, I j) → ℤ) j i => μ ⟨j, i⟩
    have hF : translationRelations (Set.range ℓ) ≤ (translationRelations T).comap F := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, _, ⟨p, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨fun j i => x ⟨j, i⟩, _, ⟨p, rfl⟩, ?_⟩
      simp only [F, map_sub, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rfl
    have h := hF hg
    rw [Submodule.mem_comap, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp,
      show (fun (μ : (Σ j, I j) → ℤ) j i => μ ⟨j, i⟩) ∘ Sigma.uncurry = id from rfl,
      Finsupp.mapDomain_id] at h
    exact h

end Verlinde.AlcoveComplex

namespace KTheory.ConjugationTwisting

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L]
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base}
  {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {e : (Σ j, I j) ≃ ↥b.support}
  {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P}

/-- **The monodromies along the simple coroots of a twisting of a level.** -/
theorem HasLevel.monodromy_eq {k : J → ℤ} (hk : HasLevel φ H C e τ k)
    {a : ((Σ j, I j) → ℝ) → G}
    (ha : ∀ y, toMatrix G (a y) = NormedSpace.exp (∑ x, y x •
      ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H))))
    {ℓ : (Σ j, I j) → (Σ j, I j) → ℤ}
    (hℓ : ∀ x, τ.HasLoopMonodromy a (fun s => Conjugation.mk (a (Pi.single x s)))
      fun y => (ℓ x y : ℝ)) :
    (∀ j i i', 2 * ((C j).d i' : ℤ) * ℓ ⟨j, i⟩ ⟨j, i'⟩ =
        k j * (C j).cartan i i' * (C j).rootNorm (C j).highestRoot) ∧
      ∀ j j' i i', j ≠ j' → ℓ ⟨j, i⟩ ⟨j', i'⟩ = 0 := by
  obtain ⟨a', ha', -, -, hmon⟩ := hk.exists_monodromy
  obtain rfl : a' = a := funext fun y => toMatrix_injective ((ha' y).trans (ha y).symm)
  have hmon' : ∀ j i, ∃ ℓ' : (Σ j, I j) → ℝ,
      (∀ i', ℓ' ⟨j, i'⟩ =
        k j * (C j).cartan i i' * (C j).rootNorm (C j).highestRoot / (2 * (C j).d i')) ∧
      (∀ j', j' ≠ j → ∀ i', ℓ' ⟨j', i'⟩ = 0) ∧
      (fun y => (ℓ ⟨j, i⟩ y : ℝ)) = ℓ' := fun j i => by
    obtain ⟨ℓ', hsame, hother, hℓ'⟩ := hmon j i
    refine ⟨ℓ', hsame, hother, (hℓ ⟨j, i⟩).unique ?_⟩
    convert hℓ' using 4
    congr 1
    exact Subsingleton.elim _ _
  refine ⟨fun j i i' => ?_, fun j j' i i' hne => ?_⟩ <;>
    obtain ⟨ℓ', hsame, hother, heq⟩ := hmon' j i
  · have h := congrFun heq ⟨j, i'⟩
    rw [hsame] at h
    have hd : ((C j).d i' : ℝ) ≠ 0 := by exact_mod_cast ((C j).d_pos i').ne'
    refine Int.cast_injective (α := ℝ) ?_
    push_cast
    rw [h]
    field_simp
  · have h := congrFun heq ⟨j', i'⟩
    rw [hother j' hne.symm] at h
    exact_mod_cast h

end KTheory.ConjugationTwisting
