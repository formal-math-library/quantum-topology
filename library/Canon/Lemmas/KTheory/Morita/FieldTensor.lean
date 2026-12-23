/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Morita.FieldOperators
import Canon.Lemmas.KTheory.TensorHilbert
import Mathlib.Topology.PartitionOfUnity

/-!
# Tensor products with square integrable functions

If the Hilbert space `M` is the tensor product of `H` and `K`, the square integrable functions from
a compact group to `M` are the tensor product of `H` and those to `K`.

## Main definitions

* `KTheory.fieldTensor`: the tensor product of a vector and a square integrable function.

## Main results

* `KTheory.dense_fieldTensor`: the span of the tensors is dense.
-/

open MeasureTheory UniformSpace FurtherNotions.CrossedProduct
open scoped Topology

noncomputable section

namespace KTheory

variable {G H K M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {T : H →ₗ[ℂ] K →ₗ[ℂ] M}

/-- The tensors with a vector `v`. -/
def vectorTensor (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (v : H) : K →L[ℂ] M :=
  (T v).mkContinuous ‖v‖ fun w => (norm_tensor_eq hT v w).le

/-- The tensors of a vector with the values of a continuous function. -/
def tensorFun (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w') (v : H) :
    PreL2 G K →L[ℂ] PreL2 G M :=
  LinearMap.mkContinuous
    { toFun := fun ξ => (⟨fun g => T v (ξ g),
        (vectorTensor hT v).continuous.comp (map_continuous ξ)⟩ : C(G, M))
      map_add' := fun ξ η => DFunLike.ext _ _ fun g => map_add (T v) (ξ g) (η g)
      map_smul' := fun c ξ => DFunLike.ext _ _ fun g => map_smul (T v) c (ξ g) } ‖v‖ fun ξ => by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, preL2_norm_sq, preL2_norm_sq, ← integral_const_mul]
    refine (integral_congr_ae (.of_forall fun g => ?_)).le
    change ‖T v (ξ g)‖ ^ 2 = ‖v‖ ^ 2 * ‖ξ g‖ ^ 2
    rw [norm_tensor_eq hT, mul_pow]

theorem tensorFun_apply (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (v : H) (ξ : PreL2 G K) (g : G) : tensorFun hT v ξ g = T v (ξ g) := rfl

/-- Two continuous maps of the square integrable functions that agree on continuous functions are
equal. -/
theorem eq_of_forall_coe {f f' : L2 G K → L2 G M} (hf : Continuous f) (hf' : Continuous f')
    (h : ∀ ξ : PreL2 G K, f (ξ : L2 G K) = f' (ξ : L2 G K)) (x : L2 G K) : f x = f' x := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq hf hf'
  | ih ξ => exact h ξ

variable (G) in
/-- **The tensor product of a vector and a square integrable function.** -/
def fieldTensor (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w') :
    H →ₗ[ℂ] L2 G K →ₗ[ℂ] L2 G M where
  toFun v := (tensorFun hT v).completion.toLinearMap
  map_add' v v' := LinearMap.ext <| eq_of_forall_coe (tensorFun hT (v + v')).completion.continuous
    ((tensorFun hT v).completion.continuous.add (tensorFun hT v').completion.continuous) fun ξ => by
      change (tensorFun hT (v + v')).completion (ξ : L2 G K) =
        (tensorFun hT v).completion (ξ : L2 G K) + (tensorFun hT v').completion (ξ : L2 G K)
      rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
        ContinuousLinearMap.completion_apply_coe, ← Completion.coe_add]
      congr 1
      exact DFunLike.ext _ _ fun g => by
        rw [tensorFun_apply, map_add]
        rfl
  map_smul' c v := LinearMap.ext <| eq_of_forall_coe (tensorFun hT (c • v)).completion.continuous
    ((tensorFun hT v).completion.continuous.const_smul c) fun ξ => by
      change (tensorFun hT (c • v)).completion (ξ : L2 G K) =
        c • (tensorFun hT v).completion (ξ : L2 G K)
      rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
        ← Completion.coe_smul]
      congr 1
      exact DFunLike.ext _ _ fun g => by
        rw [tensorFun_apply, map_smul]
        rfl

theorem fieldTensor_coe (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (v : H) (ξ : PreL2 G K) :
    fieldTensor G hT v (ξ : L2 G K) = (tensorFun hT v ξ : PreL2 G M) :=
  ContinuousLinearMap.completion_apply_coe (tensorFun hT v) ξ

theorem continuous_fieldTensor
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w') (v : H) :
    Continuous (fieldTensor G hT v) :=
  (tensorFun hT v).completion.continuous

/-- The tensors multiply inner products. -/
theorem inner_fieldTensor
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w') (v v' : H)
    (x x' : L2 G K) :
    inner ℂ (fieldTensor G hT v x) (fieldTensor G hT v' x') = inner ℂ v v' * inner ℂ x x' := by
  have h := continuous_fieldTensor (G := G) hT v
  have h' := continuous_fieldTensor (G := G) hT v'
  induction x, x' using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih ξ η =>
    rw [fieldTensor_coe, fieldTensor_coe, Completion.inner_coe, Completion.inner_coe, preL2_inner,
      preL2_inner, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun g => hT _ _ _ _)

omit [MeasurableSpace G] [BorelSpace G] in
/-- A continuous function is near a finite sum of multiples of vectors by continuous functions. -/
theorem exists_sum_smul_near (η : C(G, M)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : Finset G) (φ : t → C(G, ℂ)), ∀ g, ‖η g - ∑ i, φ i g • η i‖ ≤ ε := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun a => {g | ‖η g - η a‖ < ε})
    (fun a => isOpen_lt (by fun_prop) continuous_const)
    fun g _ => Set.mem_iUnion.2 ⟨g, by simpa using hε⟩
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : t => {g | ‖η g - η i‖ < ε}) (fun a => isOpen_lt (by fun_prop) continuous_const)
    (ht.trans (Set.iUnion₂_subset fun i hi =>
      Set.subset_iUnion (fun i : t => {g | ‖η g - η i‖ < ε}) ⟨i, hi⟩))
  refine ⟨t, fun i => ⟨fun g => (f i g : ℂ), by fun_prop⟩, fun g => ?_⟩
  have h1 : ∑ i, f i g = 1 := by rw [← finsum_eq_sum_of_fintype, f.sum_eq_one (Set.mem_univ g)]
  have h2 : η g - ∑ i, (f i g : ℂ) • η i = ∑ i, (f i g : ℂ) • (η g - η i) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Complex.ofReal_sum, h1,
      Complex.ofReal_one, one_smul]
  change ‖η g - ∑ i, (f i g : ℂ) • η i‖ ≤ ε
  rw [h2, ← one_mul ε, ← h1, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (f.nonneg i g)]
  rcases eq_or_ne (f i g) 0 with h | h
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (hf i (subset_tsupport _ h)).le (f.nonneg i g)

variable (G M) in
/-- The multiples of vectors by a continuous function. -/
def smulFun (φ : C(G, ℂ)) : M →ₗ[ℂ] L2 G M where
  toFun m :=
    ((show PreL2 G M from (⟨fun g => φ g • m, by fun_prop⟩ : C(G, M)) : PreL2 G M) : L2 G M)
  map_add' m m' := by
    rw [← Completion.coe_add]
    congr 1
    exact DFunLike.ext _ _ fun g => smul_add (φ g) m m'
  map_smul' c m := by
    rw [← Completion.coe_smul]
    congr 1
    exact DFunLike.ext _ _ fun g => smul_comm (φ g) c m

theorem continuous_smulFun (φ : C(G, ℂ)) : Continuous (smulFun G M φ) :=
  continuousOn_univ.1 (continuousOn_coe (Continuous.continuousOn
    ((φ.continuous.comp continuous_snd).smul continuous_fst)))

/-- **The span of the tensors is dense.** -/
theorem dense_fieldTensor
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (Set.range fun q : H × K => T q.1 q.2)).topologicalClosure = ⊤) :
    (Submodule.span ℂ (Set.range fun q : H × L2 G K =>
      fieldTensor G hT q.1 q.2)).topologicalClosure = ⊤ := by
  set S := (Submodule.span ℂ (Set.range fun q : H × L2 G K =>
    fieldTensor G hT q.1 q.2)).topologicalClosure with hS
  have hcl : IsClosed (S : Set (L2 G M)) := Submodule.isClosed_topologicalClosure _
  -- multiples of a vector by a continuous function
  have key : ∀ (φ : C(G, ℂ)) (m : M), smulFun G M φ m ∈ S := fun φ m => by
    have h : (⊤ : Submodule ℂ M) ≤ S.comap (smulFun G M φ) := by
      rw [← hd]
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
        (hcl.preimage (continuous_smulFun φ))
      rintro _ ⟨q, rfl⟩
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span
        ⟨(q.1, smulFun G K φ q.2), (fieldTensor_coe hT _ _).trans ?_⟩)
      exact congrArg _ (DFunLike.ext _ _ fun g => map_smul (T q.1) (φ g) q.2)
    exact h trivial
  refine Submodule.eq_top_iff'.2 fun x => ?_
  have hx : x ∈ closure (Set.range fun η : PreL2 G M => (η : L2 G M)) :=
    Completion.denseRange_coe x
  refine closure_minimal ?_ hcl hx
  rintro _ ⟨η, rfl⟩
  refine hcl.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨t, φ, hφ⟩ := exists_sum_smul_near (show C(G, M) from η) (half_pos hε)
  refine ⟨∑ i, smulFun G M (φ i) (η i), S.sum_mem fun i _ => key _ _, ?_⟩
  let ζ : t → PreL2 G M := fun i => (⟨fun g => φ i g • η i, by fun_prop⟩ : C(G, M))
  have h1 : ∑ i, smulFun G M (φ i) (η i) = ((∑ i, ζ i : PreL2 G M) : L2 G M) :=
    (map_sum (Completion.toComplₗᵢ (𝕜 := ℂ) (E := PreL2 G M)) ζ _).symm
  have h2 : ∀ g, (η - ∑ i, ζ i) g = η g - ∑ i, φ i g • η i := fun g => by
    let ev : PreL2 G M →+ M :=
      { toFun := fun ξ => ξ g, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change ev (η - ∑ i, ζ i) = _
    rw [map_sub, map_sum]
    rfl
  rw [h1, dist_eq_norm, ← Completion.coe_sub, Completion.norm_coe]
  refine (preL2_norm_le (half_pos hε).le fun g => ?_).trans_lt (half_lt_self hε)
  rw [h2]
  exact hφ g

/-- The tensors with a field of operators: if each operator of the field `U` takes `v ⊗ w` to
`v' ⊗ W w`, so does its operator. -/
theorem fieldOp_fieldTensor [CompleteSpace K] [CompleteSpace M]
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    {U : G → unitary (M →L[ℂ] M)} {W : G → unitary (K →L[ℂ] K)} (hU : IsStrongOn U Set.univ)
    (hW : IsStrongOn W Set.univ) {v v' : H}
    (h : ∀ g w, (U g : M →L[ℂ] M) (T v w) = T v' ((W g : K →L[ℂ] K) w)) (x : L2 G K) :
    (fieldOp hU : L2 G M →L[ℂ] L2 G M) (fieldTensor G hT v x) =
      fieldTensor G hT v' ((fieldOp hW : L2 G K →L[ℂ] L2 G K) x) :=
  eq_of_forall_coe
    ((fieldOp hU : L2 G M →L[ℂ] L2 G M).continuous.comp (continuous_fieldTensor hT v))
    ((continuous_fieldTensor hT v').comp (fieldOp hW : L2 G K →L[ℂ] L2 G K).continuous)
    (fun ξ => by
      rw [Function.comp_apply, Function.comp_apply, fieldTensor_coe, fieldOp_coe, fieldOp_coe,
        fieldTensor_coe]
      congr 1
      exact DFunLike.ext _ _ fun g => h g (ξ g)) x

/-- Translations act on the second factor. -/
theorem leftTranslation_fieldTensor [CompleteSpace K] [CompleteSpace M]
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w') (g : G) (v : H)
    (x : L2 G K) :
    (leftTranslation G M g : L2 G M →L[ℂ] L2 G M) (fieldTensor G hT v x) =
      fieldTensor G hT v ((leftTranslation G K g : L2 G K →L[ℂ] L2 G K) x) :=
  eq_of_forall_coe
    ((leftTranslation G M g : L2 G M →L[ℂ] L2 G M).continuous.comp (continuous_fieldTensor hT v))
    ((continuous_fieldTensor hT v).comp (leftTranslation G K g : L2 G K →L[ℂ] L2 G K).continuous)
    (fun ξ => by
      rw [Function.comp_apply, Function.comp_apply, fieldTensor_coe, leftTranslation_coe,
        leftTranslation_coe, fieldTensor_coe]
      rfl) x

end KTheory
