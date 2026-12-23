/-
Blocks with linearly independent coefficients over an algebraic group.
-/
import Canon.Lemmas.AffineGroup.AdjointDeterminant
import Canon.Lemmas.Lie.Cohomology.Whitehead
import Canon.Lemmas.FurtherProofs.BundleQuotient.IrreducibleBlocks

/-!
# Blocks over an algebraic group

A representation in blocks of a connected algebraic group with perfect Lie algebra is irreducible in
blocks if the coefficients of each block are linearly independent: a subspace that is stable under
the Lie algebra is stable under distributions at the unit, which gives a relation between the
coefficients.

## Main results

* `BundleQuotient.vecMul_distribution_mem`: stable subspaces are stable under distributions.
* `BundleQuotient.BlockRepresentation.isIrreducible_of_linearIndependent`
-/

noncomputable section

open HopfAlgebra

universe u

namespace BundleQuotient

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A subspace that is stable under the Lie algebra is stable under distributions. -/
theorem vecMul_distribution_mem {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c) {U : Submodule k (Fin n → k)}
    (hU : ∀ ξ, ∀ u ∈ U, (fun j ↦ ∑ i, u i * PointDerivation.toForm k H ξ (c i j)) ∈ U)
    (x : UniversalEnvelopingAlgebra k (PointDerivation k H)) :
    ∀ u ∈ U, (fun j ↦ ∑ i, u i * (distribution k H x).ofConv (c i j)) ∈ U := by
  induction x using UniversalEnvelopingAlgebra.hopfAlgebra.induction k (PointDerivation k H) with
  | hr r =>
    intro u hu
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.convOne_def]
    convert U.smul_mem r hu using 1
    ext j
    simp [hc.2, mul_comm]
  | hι ξ => rw [distribution_ι]; exact hU ξ
  | hmul x y hx hy =>
    intro u hu
    convert hy _ (hx u hu) using 1
    ext j
    simp only [map_mul, LinearMap.convMul_apply, hc.1, map_sum, TensorProduct.map_tmul,
      LinearMap.mul'_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  | hadd x y hx hy =>
    intro u hu
    convert U.add_mem (hx u hu) (hy u hu) using 1
    ext j
    simp [mul_add, Finset.sum_add_distrib]

/-- A character of a group with perfect Lie algebra has zero differential. -/
theorem toForm_eq_zero_of_isGroupLikeElem [Module.Finite k (PointDerivation k H)]
    [LieAlgebra.IsKilling k (PointDerivation k H)] {d : H} (hd : IsGroupLikeElem k d)
    (ξ : PointDerivation k H) : PointDerivation.toForm k H ξ d = 0 := by
  have hξ : ξ ∈ LieAlgebra.derivedSeries k (PointDerivation k H) 1 :=
    LieAlgebra.IsKilling.derivedSeries_one_eq_top k (PointDerivation k H) ▸ LieSubmodule.mem_top ξ
  rw [← LieSubmodule.mem_toSubmodule, LieAlgebra.derivedSeries_def,
    LieAlgebra.derivedSeriesOfIdeal_succ, LieSubmodule.lieIdeal_oper_eq_linear_span] at hξ
  induction hξ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨a, _⟩, ⟨b, _⟩, rfl⟩ := hy
    simp [PointDerivation.toForm_lie, LinearMap.convMul_apply, hd.comul_eq_tmul_self, mul_comm]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]

/-- **Blocks with linearly independent coefficients are irreducible under the Lie algebra** of a
connected group with perfect Lie algebra, and have determinant one. -/
theorem BlockRepresentation.isIrreducible_of_linearIndependent [IsAlgClosed k] [CharZero k]
    [Algebra.FiniteType k H] [IsDomain H] [LieAlgebra.IsKilling k (PointDerivation k H)]
    {V : BlockRepresentation k H}
    (h : ∀ b, LinearIndependent k fun p : {i // V.block i = b} × {i // V.block i = b} ↦
      V.c p.1 p.2) : V.IsIrreducible := by
  refine ⟨fun b U hU hstab ↦ ?_, fun b ↦ ?_⟩
  · by_contra! hne
    obtain ⟨h0, v, hv, hvU⟩ := hne
    obtain ⟨u, hu, hu0⟩ := U.ne_bot_iff.1 h0
    obtain ⟨l, hlv, hl⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hvU inferInstance
    let e (j : Fin V.n) : k := l fun j' ↦ if j = j' then 1 else 0
    have key (i j) (hi : V.block i = b) (hj : V.block j = b) : u i * e j = 0 := by
      refine Fintype.linearIndependent_iff.1 (h b) (fun p ↦ u p.1 * e p.2) ?_ (⟨i, hi⟩, ⟨j, hj⟩)
      refine eq_zero_of_forall_distribution_eq_zero (k := k) fun x ↦ ?_
      have hx := LinearMap.le_ker_iff_map.2 hl (vecMul_distribution_mem V.isComatrix hstab x u hu)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at hx
      refine Eq.trans ?_ hx
      simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
      rw [← Fintype.sum_prod_type_right' fun i j ↦
        u i * (distribution k H x).ofConv (V.c i j) * e j]
      refine Fintype.sum_of_injective (Prod.map Subtype.val Subtype.val)
        (Subtype.val_injective.prodMap Subtype.val_injective) _ _ (fun q hq ↦ ?_) fun p ↦
          mul_right_comm _ _ _
      by_cases hb : V.block q.1 = b
      · rw [V.eq_zero_of_block_ne q.1 q.2 fun h' ↦ hq ⟨(⟨q.1, hb⟩, ⟨q.2, h' ▸ hb⟩), rfl⟩, map_zero,
          mul_zero, zero_mul]
      · rw [hU u hu _ hb, zero_mul, zero_mul]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu0
    have hib : V.block i = b := by_contra fun h ↦ hi (hU u hu i h)
    refine hlv ((LinearMap.pi_apply_eq_sum_univ l v).trans (Finset.sum_eq_zero fun j _ ↦ ?_))
    by_cases hj : V.block j = b
    · exact smul_eq_zero_of_right _ ((mul_eq_zero.1 (key i j hib hj)).resolve_left hi)
    · rw [hv j hj, zero_smul]
  · let e := (Fintype.equivFin {i // V.block i = b}).symm
    have hc : FDComod.IsComatrix (k := k) fun i j ↦ V.c (e i) (e j) := by
      refine ⟨fun i j ↦ (V.isComatrix.1 _ _).trans ?_, fun i j ↦ (V.isComatrix.2 _ _).trans ?_⟩
      · refine (Fintype.sum_of_injective (fun l ↦ (e l).1) (Subtype.val_injective.comp e.injective)
          _ _ (fun l hl ↦ ?_) fun _ ↦ rfl).symm
        rw [V.eq_zero_of_block_ne _ l fun h' ↦ hl ⟨e.symm ⟨l, h'.symm.trans (e i).2⟩, by simp⟩,
          TensorProduct.zero_tmul]
      · exact if_congr (Subtype.val_inj.trans e.injective.eq_iff) rfl rfl
    rw [← Matrix.det_submatrix_equiv_self e]
    exact eq_one_of_isGroupLikeElem (isGroupLikeElem_det hc)
      (toForm_eq_zero_of_isGroupLikeElem (isGroupLikeElem_det hc))

end BundleQuotient

end
