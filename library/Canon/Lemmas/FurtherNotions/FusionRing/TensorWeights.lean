/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.FusionRing.TensorForms

/-!
# The weights of a tensor product

The tensor product of the irreducible representations of highest weights `a` and `x` of a simple
complex Lie algebra is a sum of irreducible representations, of highest weights `z 1, …, z n`.  The
product of the Weyl characters of `a` and `x` is the sum of those of the `z j`, and the forms that
count the summands of highest weight `y` are at least as many as the `j` with `z j = y`.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra Module QuantumGroup
open scoped TensorProduct

namespace FurtherNotions.FusionRing

variable {ι : Type*} [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {H : LieSubalgebra ℂ g} {b : LieAlgebra.Basis ι H}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {R : g →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- A basis of vectors that have a weight. -/
theorem exists_weightBasis [FiniteDimensional ℂ V] (htop : ⨆ μ, b.weightVectors R μ = ⊤) :
    ∃ (n : ℕ) (B : Module.Basis (Fin n) ℂ V) (wt : Fin n → ι → ℤ),
      ∀ i, B i ∈ b.weightVectors R (wt i) := by
  obtain ⟨s, hs, hspan, hind⟩ := exists_linearIndependent ℂ (⋃ μ, (b.weightVectors R μ : Set V))
  have h : ⊤ ≤ Submodule.span ℂ (Set.range ((↑) : s → V)) := by
    rw [Subtype.range_coe, hspan, ← htop]
    exact iSup_le fun μ u hu => Submodule.subset_span (Set.mem_iUnion_of_mem μ hu)
  let B := Module.Basis.mk hind h
  have := Module.Finite.finite_basis B
  choose wt hwt using fun i : s => Set.mem_iUnion.1 (hs i.2)
  refine ⟨_, B.reindex (Finite.equivFin s), fun i => wt ((Finite.equivFin s).symm i), fun i => ?_⟩
  rw [B.reindex_apply, Module.Basis.mk_apply]
  exact hwt _

/-- The number of the vectors of one weight in such a basis. -/
theorem finrank_weightVectors_eq_card {κ : Type*} [Finite κ] (B : Module.Basis κ ℂ V)
    {wt : κ → ι → ℤ} (hB : ∀ i, B i ∈ b.weightVectors R (wt i)) (μ : ι → ℤ) :
    finrank ℂ (b.weightVectors R μ) = Nat.card {i // wt i = μ} := by
  classical
  have := Fintype.ofFinite κ
  have hcoord (i : κ) (j : ι) (u : V) : B.coord i (R (b.h j) u) = wt i j * B.coord i u := by
    refine LinearMap.congr_fun (f := B.coord i ∘ₗ R (b.h j)) (g := (wt i j : ℂ) • B.coord i)
      (B.ext fun k => ?_) u
    rw [LinearMap.comp_apply, Basis.mem_weightVectors.1 (hB k), map_smul, LinearMap.smul_apply,
      B.coord_apply, B.repr_self, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · rw [smul_zero, smul_zero]
  have h : b.weightVectors R μ = Submodule.span ℂ (Set.range fun i : {i // wt i = μ} => B i) := by
    refine le_antisymm (fun u hu => ?_) (Submodule.span_le.2 ?_)
    · rw [← B.sum_repr u]
      refine sum_mem fun i _ => ?_
      by_cases hi : wt i = μ
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
        have h1 := hcoord i j u
        rw [Basis.mem_weightVectors.1 hu, map_smul, smul_eq_mul, ← sub_eq_zero, ← sub_mul] at h1
        have h2 : B.repr u i = 0 := (mul_eq_zero.1 h1).resolve_left fun h => hj
          (by exact_mod_cast (sub_eq_zero.1 h).symm)
        rw [h2, zero_smul]
        exact zero_mem _
    · rintro _ ⟨i, rfl⟩
      have h1 := hB i
      rwa [i.2] at h1
  have h1 : LinearIndependent ℂ fun i : {i // wt i = μ} => B i :=
    B.linearIndependent.comp _ Subtype.val_injective
  rw [h, finrank_span_eq_card h1, Nat.card_eq_fintype_card]

/-- The character of a representation from such a basis. -/
theorem eq_sum_single {κ : Type*} [Fintype κ] (B : Module.Basis κ ℂ V)
    {wt : κ → ι → ℤ} (hB : ∀ i, B i ∈ b.weightVectors R (wt i)) {E : AddMonoidAlgebra ℤ (ι → ℤ)}
    (hE : ∀ μ, (finrank ℂ (b.weightVectors R μ) : ℤ) = E.coeff μ) :
    E = ∑ i, AddMonoidAlgebra.single (wt i) 1 := by
  classical
  refine AddMonoidAlgebra.ext (Finsupp.ext fun μ => ?_)
  rw [← hE, finrank_weightVectors_eq_card B hB, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> rfl

variable [IsSimple ℂ g] [FiniteDimensional ℂ g] [FiniteDimensional ℂ V] {C : CartanDatum ι}
  {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {T : g →ₗ⁅ℂ⁆ Module.End ℂ W} {v : V} {w : W} {a x : ι → ℕ}

/-- **The highest weights of the summands** of the tensor product of two irreducible
representations. -/
theorem exists_weights_tensor (hC : C.IsFiniteType) (hA : ∀ i j, b.A i j = C.cartan j i)
    (hR : ∀ S : Submodule ℂ V, (∀ x, ∀ u ∈ S, R x u ∈ S) → S = ⊥ ∨ S = ⊤) (hv : v ≠ 0)
    (hev : ∀ i, R (b.e i) v = 0) (hwv : v ∈ b.weightVectors R fun i => a i)
    (hT : ∀ S : Submodule ℂ W, (∀ x, ∀ u ∈ S, T x u ∈ S) → S = ⊥ ∨ S = ⊤) (hw : w ≠ 0)
    (hew : ∀ i, T (b.e i) w = 0) (hww : w ∈ b.weightVectors T fun i => x i) :
    ∃ (n : ℕ) (z : Fin n → ι → ℤ), (∀ j, C.IsDominant (z j)) ∧
      C.weylCharacter (fun i => a i) * C.weylCharacter (fun i => x i) =
        ∑ j, C.weylCharacter (z j) ∧
      ∀ y : ι → ℕ, Nat.card {j // z j = fun i => (y i : ℤ)} ≤ finrank ℂ (tensorForms b R x y) := by
  obtain ⟨n, z, hz, hchar, hcard⟩ := exists_weights b (tensorAction R T) hC hA
  refine ⟨n, z, hz, ?_, fun y => (hcard _).trans
    (finrank_lowestForms_tensorAction_le hT hw hew hww y)⟩
  obtain ⟨p, B, wt, hB⟩ := exists_weightBasis (Basis.iSup_weightVectors_eq_top hR hv hwv)
  obtain ⟨q, B', wt', hB'⟩ := exists_weightBasis (Basis.iSup_weightVectors_eq_top hT hw hww)
  have h := eq_sum_single (B.tensorProduct B') (wt := fun i => wt i.1 + wt' i.2)
    (b := b) (R := tensorAction R T) (fun i => Basis.mem_weightVectors.2 fun j => ?_)
    (E := ∑ j, C.weylCharacter (z j)) fun μ => ?_
  · rw [h, eq_sum_single B hB fun μ => b.finrank_weightVectors hA hR hv
      (fun i => Int.natCast_nonneg (a i)) hev hwv μ, eq_sum_single B' hB' fun μ =>
      b.finrank_weightVectors hA hT hw (fun i => Int.natCast_nonneg (x i)) hew hww μ,
      Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun i _ => by rw [AddMonoidAlgebra.single_mul_single, one_mul]
  · rw [Module.Basis.tensorProduct_apply, tensorAction_tmul, Basis.mem_weightVectors.1 (hB i.1),
      Basis.mem_weightVectors.1 (hB' i.2), TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      ← add_smul, Pi.add_apply, Int.cast_add]
  · rw [hchar, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]

end FurtherNotions.FusionRing
