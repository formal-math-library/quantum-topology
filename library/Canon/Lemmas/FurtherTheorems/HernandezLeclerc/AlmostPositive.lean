/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.HernandezLeclerc.RootExpansion
import Canon.Lemmas.FurtherNotions.FusionRing.NormTwo
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.BipartiteRank
import Canon.Lemmas.RootSystem.LevelWeights

/-!
# Almost positive roots of a simply laced datum

On the block of all exchangeable labels the almost positive roots are the positive roots of the
Cartan datum and the negatives of its simple roots.

## Main statements

* `FurtherTheorems.HernandezLeclerc.isAlmostPositive_iff`.
-/

noncomputable section

namespace FurtherTheorems.HernandezLeclerc

open QuantumGroup QuantumGroup.QuantumAffine Cluster Finset

variable {n : ℕ} {C : CartanDatum (Fin n)}

/-- The form of the block of all exchangeable labels is the square length of the root lattice. -/
theorem blockForm_eq_rootNorm (hfin : C.IsFiniteType) (hd : C.IsSymmetric) (γ : Fin n → ℤ) :
    blockForm (bipartiteAdjacency C.cartan) univ (γ ∘ mutableVertex) = C.rootNorm γ := by
  symm
  rw [blockForm, ← (mutableEquiv n).sum_comp, CartanDatum.rootNorm, CartanDatum.form]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hd i, Nat.cast_one, one_mul, CartanDatum.toWeight, Finset.sum_apply,
    ← (mutableEquiv n).sum_comp]
  simp only [Function.comp_apply, mutableVertex_mutableEquiv]
  congr 1
  have h2 : ∀ j, γ j * C.cartan i j = (if j = i then 2 * γ i else 0) -
      (bipartiteAdjacency C.cartan (mutableEquiv n j) (mutableEquiv n i) : ℤ) * γ j := fun j => by
    rcases eq_or_ne j i with rfl | hji
    · simp [bipartiteAdjacency, C.cartan_diag, mul_comm]
    · have h1 := neg_one_le_cartan_of_isSymmetric hfin hd hji
      have h2 := C.cartan_nonpos j i hji
      have h3 := C.symm i j
      rw [hd i, hd j, Nat.cast_one, one_mul, one_mul] at h3
      rw [if_neg hji]
      simp only [bipartiteAdjacency, mutableVertex_mutableEquiv]
      rcases (show C.cartan j i = -1 ∨ C.cartan j i = 0 by omega) with h | h <;>
        simp [h3, h]
  simp only [Pi.smul_apply, smul_eq_mul, CartanDatum.simpleRoot, h2,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **The almost positive roots** of the block are the positive roots and the negatives of the
simple roots. -/
theorem isAlmostPositive_iff (hfin : C.IsFiniteType) (hd : C.IsSymmetric) (γ : Fin n → ℤ) :
    IsAlmostPositive (bipartiteAdjacency C.cartan) univ (γ ∘ mutableVertex) ↔
      γ ∈ C.positiveRoots ∨ ∃ i, γ = -Pi.single i 1 := by
  rw [IsAlmostPositive, blockForm_eq_rootNorm hfin hd, or_comm]
  refine or_congr ⟨fun ⟨h0, h2⟩ => ?_, fun h => ?_⟩ ⟨?_, ?_⟩
  · refine ⟨(FurtherNotions.FusionRing.mem_shortRoots_of_rootNorm_eq_two hfin h2).1, fun i => ?_⟩
    simpa using h0 (mutableEquiv n i) (mem_univ _)
  · refine ⟨fun k _ => h.2 _, ?_⟩
    obtain ⟨j, hj⟩ := C.exists_rootNorm_eq_of_mem_roots h.1
    rw [hj, hd j]
    rfl
  · rintro ⟨t, -, ht⟩
    refine ⟨mutableVertex t, funext fun i => ?_⟩
    have h := ht (mutableEquiv n i) (mem_univ _)
    rw [Function.comp_apply, mutableVertex_mutableEquiv] at h
    rw [h, Pi.neg_apply, Pi.single_apply]
    obtain ⟨t, rfl⟩ := (mutableEquiv n).surjective t
    by_cases hit : i = t <;> simp [hit]
  · rintro ⟨i, rfl⟩
    refine ⟨mutableEquiv n i, mem_univ _, fun k _ => ?_⟩
    obtain ⟨k, rfl⟩ := (mutableEquiv n).surjective k
    by_cases hki : k = i <;> simp [hki]

end FurtherTheorems.HernandezLeclerc
