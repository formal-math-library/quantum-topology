/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Casimir

/-!
# Bases of the graded parts

The part of a semisimple Lie algebra with the degrees of a set, for the grading by an element of the
Cartan subalgebra, has a basis of root vectors and elements of the Cartan subalgebra.

## Main results

* `killingForm_casimirFamily`: the two families of the Casimir element are dual.
* `exists_basis_gradedPart`: the basis, with linear forms dual to it.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module LieAlgebra LieAlgebra.IsKilling

namespace FurtherTheory.GinzburgKazhdan.Generation

universe u v

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L]

open scoped Classical in
/-- The two families of the Casimir element are dual for the Killing form. -/
theorem killingForm_casimirFamily (i j : Fin (finrank K H) ⊕ H.root) :
    killingForm K L (casimirFamily H i) (dualCasimirFamily H j) = if j = i then 1 else 0 := by
  rcases i with k | α <;> rcases j with l | β <;>
    simp only [casimirFamily, dualCasimirFamily, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, if_false]
  · rw [killingForm_coe_coe, ← killingForm_coe_coe, traceForm_comm, killingForm_coe_coe,
      LinearEquiv.apply_symm_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    simp only [eq_comm]
  · rw [traceForm_comm]
    exact killingForm_rootSpace_coe _ (dualRootVector_mem β) _
  · exact killingForm_rootSpace_coe _ (rootVector_mem α) _
  · split_ifs with h
    · rw [h, killingForm_rootVector]
    · refine killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K L H (rootVector_mem α)
        (dualRootVector_mem β) fun h0 => h ?_
      rw [coe_reflectionPerm_self] at h0
      exact Subtype.ext (DFunLike.coe_injective (add_neg_eq_zero.1 h0)).symm

/-- The weights of the members of the family. -/
def casimirWeight : Fin (finrank K H) ⊕ H.root → Dual K H :=
  Sum.elim (fun _ => 0) (rootSystem H).root

theorem lie_casimirFamily (h : H) (i : Fin (finrank K H) ⊕ H.root) :
    ⁅(h : L), casimirFamily H i⁆ = casimirWeight i h • casimirFamily H i := by
  rcases i with k | α
  · exact (congrArg Subtype.val (trivial_lie_zero H H h _)).trans (zero_smul K _).symm
  · exact lie_eq_smul_of_mem_rootSpace (rootVector_mem α) h

theorem lie_dualCasimirFamily (h : H) (i : Fin (finrank K H) ⊕ H.root) :
    ⁅(h : L), dualCasimirFamily H i⁆ = -casimirWeight i h • dualCasimirFamily H i := by
  rcases i with k | α
  · refine (congrArg Subtype.val (trivial_lie_zero H H h _)).trans ?_
    simp [casimirWeight]
  · refine (lie_eq_smul_of_mem_rootSpace (dualRootVector_mem α) h).trans ?_
    rw [coe_reflectionPerm_self]
    rfl

/-- A graded part has a basis of root vectors and elements of the Cartan subalgebra. -/
theorem exists_basis_gradedPart (θ : H) (S : Set ℤ) :
    ∃ (J : Type max u v) (_ : Fintype J) (_ : DecidableEq J) (x : J → L) (ξ : J → Dual K L),
      (∀ j k, ξ k (x j) = if k = j then 1 else 0) ∧
      Submodule.span K (Set.range x) = gradedPart (θ : L) S ∧
      ∀ j, (0 ∈ S ∧ ∃ h : H, x j = h) ∨
        ∃ α : H.root, (∃ n ∈ S, (rootSystem H).root α θ = (n : ℤ)) ∧
          x j ∈ rootSpace H (α.1 : H → K) := by
  classical
  let J := {i : Fin (finrank K H) ⊕ H.root // ∃ n ∈ S, casimirWeight i θ = (n : ℤ)}
  refine ⟨J, inferInstance, inferInstance, fun j => casimirFamily H j.1,
    fun j => (killingForm K L).flip (dualCasimirFamily H j.1), fun j k => ?_, ?_, ?_⟩
  · change killingForm K L (casimirFamily H j.1) (dualCasimirFamily H k.1) = _
    rw [killingForm_casimirFamily]
    exact if_congr Subtype.ext_iff.symm rfl rfl
  · refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨⟨i, n, hn, hi⟩, rfl⟩
      exact Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn
        (End.mem_eigenspace_iff.2 ((lie_casimirFamily θ i).trans
          (congrArg (· • casimirFamily H i) hi))))
    · refine iSup₂_le fun n hn y hy => ?_
      rw [← sum_killingForm_smul_casimirFamily (H := H) y]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases h0 : killingForm K L y (dualCasimirFamily H i) = 0
      · rw [h0, zero_smul]
        exact zero_mem _
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, n, hn, ?_⟩, rfl⟩)
        have h1 := traceForm_apply_lie_apply K L L y (θ : L) (dualCasimirFamily H i)
        have h2 : ⁅(θ : L), y⁆ = (n : K) • y := End.mem_eigenspace_iff.1 hy
        rw [← lie_skew, h2, lie_dualCasimirFamily, neg_smul, map_neg, map_neg, LinearMap.neg_apply,
          map_smul, map_smul, LinearMap.smul_apply, neg_inj] at h1
        exact (mul_right_cancel₀ h0 h1).symm
  · rintro ⟨k | α, n, hn, h⟩
    · have h0 : n = 0 := Int.cast_eq_zero.1 h.symm
      exact Or.inl ⟨h0 ▸ hn, _, rfl⟩
    · exact Or.inr ⟨α, ⟨n, hn, h⟩, rootVector_mem α⟩

end FurtherTheory.GinzburgKazhdan.Generation
