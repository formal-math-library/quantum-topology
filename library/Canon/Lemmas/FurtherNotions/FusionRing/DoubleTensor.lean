/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Generators

/-!
# Tensor products of families with two indices

The tensor product of a family of vector spaces with two indices may be formed in either order, and
the tensor product of quotients is the quotient by the tensors with a factor that is a relation.

## Main results

* `FurtherNotions.FusionRing.exists_swap`: the exchange of the two indices.
* `FurtherNotions.FusionRing.finrank_quotient_tensorRelations`: quotients of the factors.
-/

noncomputable section

open scoped TensorProduct
open Module PiTensorProduct

namespace FurtherNotions.FusionRing

variable {K : Type*} [Field K] {J : Type*}

section Double

variable {ι : Type*} [Finite ι] {M : ι → J → Type*} [∀ i j, AddCommGroup (M i j)]
  [∀ i j, Module K (M i j)]

/-- Linear maps that agree on the tensor products of pure tensors are equal. -/
theorem ext_tprod_tprod {N : Type*} [AddCommGroup N] [Module K N]
    {f f' : (⨂[K] i, ⨂[K] j, M i j) →ₗ[K] N} (h : ∀ m : ∀ i j, M i j,
      f (tprod K fun i => tprod K (m i)) = f' (tprod K fun i => tprod K (m i))) : f = f' :=
  ext_of_span_eq_top (g := fun _ m => tprod K m) (fun _ => span_tprod_eq_top) h

/-- **The two indices may be exchanged.** -/
theorem exists_swap [Finite J] :
    ∃ σ : (⨂[K] i, ⨂[K] j, M i j) ≃ₗ[K] ⨂[K] j, ⨂[K] i, M i j, ∀ m : ∀ i j, M i j,
      σ (tprod K fun i => tprod K (m i)) = tprod K fun j => tprod K fun i => m i j := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite J
  let b : ∀ i j, Basis (Basis.ofVectorSpaceIndex K (M i j)) K (M i j) := fun i j =>
    Basis.ofVectorSpace K (M i j)
  let B := (Basis.piTensorProduct fun i => Basis.piTensorProduct (b i)).reindex (Equiv.piComm _)
  let B' := Basis.piTensorProduct fun j => Basis.piTensorProduct fun i => b i j
  refine ⟨B.repr.trans B'.repr.symm, fun m => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  ext p
  simp only [B, B', Basis.repr_reindex_apply, Basis.piTensorProduct_repr_tprod_apply]
  exact Finset.prod_comm

end Double

variable {T : J → Type*} [∀ j, AddCommGroup (T j)] [∀ j, Module K (T j)]

/-- The span of the pure tensors with a factor in one of the subspaces. -/
def tensorRelations (R : ∀ j, Submodule K (T j)) : Submodule K (⨂[K] j, T j) :=
  Submodule.span K {w | ∃ (j : J) (t : ∀ j, T j), t j ∈ R j ∧ w = tprod K t}

/-- The relations are the kernel of the map to the tensor product of the quotients. -/
theorem ker_map_mkQ [Finite J] (R : ∀ j, Submodule K (T j)) :
    LinearMap.ker (PiTensorProduct.map fun j => (R j).mkQ) = tensorRelations R := by
  classical
  have := Fintype.ofFinite J
  refine le_antisymm (fun w hw => ?_) (Submodule.span_le.2 ?_)
  · choose s hs using fun j => LinearMap.exists_rightInverse_of_surjective _ (R j).range_mkQ
    have hp : ∀ j u, u - s j ((R j).mkQ u) ∈ R j := fun j u =>
      (Submodule.Quotient.eq _).1 (LinearMap.congr_fun (hs j) ((R j).mkQ u)).symm
    have key : ∀ w, w - PiTensorProduct.map (fun j => s j ∘ₗ (R j).mkQ) w ∈ tensorRelations R := by
      intro w
      induction w using PiTensorProduct.induction_on with
      | smul_tprod r t =>
        rw [map_smul, ← smul_sub, map_tprod]
        refine Submodule.smul_mem _ r ?_
        have h : ∀ S : Finset J, tprod K t - tprod K (S.piecewise
            (fun j => (s j ∘ₗ (R j).mkQ) (t j)) t) ∈ tensorRelations R := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih =>
            rw [Finset.piecewise_insert, ← sub_add_sub_cancel]
            refine add_mem ih ?_
            set u := S.piecewise (fun j => (s j ∘ₗ (R j).mkQ) (t j)) t
            have hu : u a = t a := Finset.piecewise_eq_of_notMem _ _ _ ha
            rw [MultilinearMap.map_update, sub_sub_cancel, hu]
            exact Submodule.subset_span ⟨a, _, by rw [Function.update_self]; exact hp a _, rfl⟩
        simpa using h Finset.univ
      | add a b ha hb => rw [map_add, add_sub_add_comm]; exact add_mem ha hb
    have h := key w
    rw [PiTensorProduct.map_comp, LinearMap.comp_apply, LinearMap.mem_ker.1 hw, map_zero,
      sub_zero] at h
    exact h
  · rintro _ ⟨j, t, ht, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_tprod]
    exact (tprod K).map_coord_zero j ((Submodule.Quotient.mk_eq_zero _).2 ht)

/-- **Quotients of the factors.** -/
theorem finrank_quotient_tensorRelations [Fintype J] (R : ∀ j, Submodule K (T j)) :
    finrank K ((⨂[K] j, T j) ⧸ tensorRelations R) = ∏ j, finrank K (T j ⧸ R j) := by
  have hsurj : Function.Surjective (PiTensorProduct.map fun j => (R j).mkQ) := by
    rw [← LinearMap.range_eq_top, PiTensorProduct.map_range_eq_span_tprod, eq_top_iff,
      ← span_tprod_eq_top]
    refine Submodule.span_mono ?_
    rintro _ ⟨t, rfl⟩
    choose u hu using fun j => (R j).mkQ_surjective (t j)
    exact ⟨u, congrArg _ (funext hu)⟩
  rw [← ker_map_mkQ, (LinearMap.quotKerEquivOfSurjective _ hsurj).finrank_eq]
  let b : ∀ j, Basis (Basis.ofVectorSpaceIndex K (T j ⧸ R j)) K (T j ⧸ R j) := fun j =>
    Basis.ofVectorSpace K (T j ⧸ R j)
  rw [finrank_eq_nat_card_basis (Basis.piTensorProduct b), Nat.card_pi]
  exact Finset.prod_congr rfl fun j _ => (finrank_eq_nat_card_basis (b j)).symm

end FurtherNotions.FusionRing
