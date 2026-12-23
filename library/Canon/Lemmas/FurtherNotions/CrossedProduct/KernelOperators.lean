/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.CrossedProduct.Convolution
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Integral operators with continuous kernels

A continuous function `k` on `G × G` with bounded operators of a Hilbert space `K` as values gives
the operator `(k ξ)(t) = ∫ k(t, r) ξ(r) dr` of the square integrable functions from a compact group
`G` to `K`.

## Main definitions

* `FurtherNotions.CrossedProduct.L2`: the square integrable functions, the completion of the continuous
  ones.
* `FurtherNotions.CrossedProduct.kernelOp`: the operator of a kernel.

## Main results

* `FurtherNotions.CrossedProduct.kernelOp_mul`: the product of two operators.
* `FurtherNotions.CrossedProduct.star_kernelOp`: the adjoint of an operator.
-/

open MeasureTheory KTheory KTheory.AlgAction UniformSpace
open scoped ComplexConjugate

noncomputable section

namespace FurtherNotions.CrossedProduct

variable (G K : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [InnerProductSpace ℂ K] in
/-- The continuous functions from a compact group to a Hilbert space, for the norm of the square
integrable functions. -/
def PreL2 : Type _ := C(G, K)

instance : AddCommGroup (PreL2 G K) := inferInstanceAs (AddCommGroup C(G, K))

instance : Module ℂ (PreL2 G K) := inferInstanceAs (Module ℂ C(G, K))

instance : FunLike (PreL2 G K) G K := inferInstanceAs (FunLike C(G, K) G K)

instance : ContinuousMapClass (PreL2 G K) G K := inferInstanceAs (ContinuousMapClass C(G, K) G K)

variable {G K}

/-- The square of the norm is the integral of the squares of the norms of the values. -/
theorem integral_inner_self (ξ : PreL2 G K) :
    ∫ t, inner ℂ (ξ t) (ξ t) ∂probHaar G = ((∫ t, ‖ξ t‖ ^ 2 ∂probHaar G : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  exact integral_congr_ae (.of_forall fun t => by simp [inner_self_eq_norm_sq_to_K])

/-- The inner product of the values is integrable. -/
theorem integrable_inner (ξ η : PreL2 G K) :
    Integrable (fun t => inner ℂ (ξ t) (η t)) (probHaar G) :=
  integrable_of_continuous ((map_continuous ξ).inner (map_continuous η))

variable (G K) in
/-- The inner product `∫ ⟪ξ t, η t⟫` of continuous functions. -/
abbrev preL2Core : PreInnerProductSpace.Core ℂ (PreL2 G K) where
  inner ξ η := ∫ t, inner ℂ (ξ t) (η t) ∂probHaar G
  conj_inner_symm ξ η := by
    rw [← integral_conj]
    simp only [inner_conj_symm]
  re_inner_nonneg ξ := by
    rw [integral_inner_self]
    exact integral_nonneg fun t => sq_nonneg _
  add_left ξ η ζ := by
    rw [← integral_add (integrable_inner ξ ζ) (integrable_inner η ζ)]
    exact integral_congr_ae (.of_forall fun t => inner_add_left _ _ _)
  smul_left ξ η c := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun t => inner_smul_left _ _ _)

instance : SeminormedAddCommGroup (PreL2 G K) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := preL2Core G K)

instance : InnerProductSpace ℂ (PreL2 G K) :=
  InnerProductSpace.ofCore (preL2Core G K)

/-- The inner product of continuous functions. -/
theorem preL2_inner (ξ η : PreL2 G K) :
    inner ℂ ξ η = ∫ t, inner ℂ (ξ t) (η t) ∂probHaar G := rfl

/-- The norm of continuous functions. -/
theorem preL2_norm_sq (ξ : PreL2 G K) : ‖ξ‖ ^ 2 = ∫ t, ‖ξ t‖ ^ 2 ∂probHaar G := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ξ
  rw [preL2_inner, integral_inner_self] at h
  refine Complex.ofReal_injective ?_
  rw [h]
  simp

variable (G K) in
/-- The square integrable functions from a compact group to a Hilbert space. -/
abbrev L2 : Type _ := Completion (PreL2 G K)

/-- The integral of the norm is at most the norm. -/
theorem integral_norm_le (ξ : PreL2 G K) : ∫ t, ‖ξ t‖ ∂probHaar G ≤ ‖ξ‖ := by
  set c := ∫ t, ‖ξ t‖ ∂probHaar G
  have h₁ : Integrable (fun t => ‖ξ t‖) (probHaar G) :=
    integrable_of_continuous (map_continuous ξ).norm
  have h₂ : Integrable (fun t => ‖ξ t‖ ^ 2) (probHaar G) :=
    integrable_of_continuous ((map_continuous ξ).norm.pow 2)
  have h : 0 ≤ ∫ t, (‖ξ t‖ ^ 2 + (-2 * c * ‖ξ t‖ + c ^ 2)) ∂probHaar G :=
    integral_nonneg fun t => by
      have := sq_nonneg (‖ξ t‖ - c)
      change 0 ≤ ‖ξ t‖ ^ 2 + (-2 * c * ‖ξ t‖ + c ^ 2)
      linarith
  have h₃ : Integrable (fun t => -2 * c * ‖ξ t‖ + c ^ 2) (probHaar G) :=
    (h₁.const_mul _).add (integrable_const _)
  rw [integral_add h₂ h₃, integral_add (h₁.const_mul _) (integrable_const _), integral_const_mul,
    ← preL2_norm_sq, integral_const, probReal_univ, one_smul] at h
  exact (abs_le_of_sq_le_sq' (by linarith) (norm_nonneg ξ)).2

/-- A bound for the values bounds the norm. -/
theorem preL2_norm_le {ξ : PreL2 G K} {C : ℝ} (hC : 0 ≤ C) (h : ∀ t, ‖ξ t‖ ≤ C) : ‖ξ‖ ≤ C := by
  refine abs_le_of_sq_le_sq' ?_ hC |>.2
  rw [preL2_norm_sq]
  refine (integral_mono (integrable_of_continuous ((map_continuous ξ).norm.pow 2))
    (integrable_const (C ^ 2)) fun t => pow_le_pow_left₀ (norm_nonneg _) (h t) 2).trans_eq ?_
  simp

/-- The values of a kernel at a continuous function are integrable. -/
theorem integrable_kernel (k : C(G × G, K →L[ℂ] K)) (ξ : PreL2 G K) (t : G) :
    Integrable (fun r => k (t, r) (ξ r)) (probHaar G) :=
  integrable_of_continuous (((map_continuous k).comp (Continuous.prodMk_right t)).clm_apply
    (map_continuous ξ))

/-- The operator `ξ ↦ ∫ k(·, r) ξ(r) dr` of a continuous kernel on the continuous functions. -/
def preKernelOp (k : C(G × G, K →L[ℂ] K)) : PreL2 G K →L[ℂ] PreL2 G K :=
  LinearMap.mkContinuous
    { toFun := fun ξ => (⟨fun t => ∫ r, k (t, r) (ξ r) ∂probHaar G,
        continuous_integral_left (F := fun q : G × G => k q (ξ q.2))
          ((map_continuous k).clm_apply ((map_continuous ξ).comp continuous_snd))⟩ : C(G, K))
      map_add' := fun ξ η => ContinuousMap.ext fun t => by
        refine Eq.trans ?_ (integral_add (integrable_kernel k ξ t) (integrable_kernel k η t))
        exact integral_congr_ae (.of_forall fun r => map_add (k (t, r)) _ _)
      map_smul' := fun c ξ => ContinuousMap.ext fun t => by
        refine Eq.trans ?_ (integral_smul c _)
        exact integral_congr_ae (.of_forall fun r => map_smul (k (t, r)) _ _) } ‖k‖ fun ξ => by
    refine preL2_norm_le (by positivity) fun t => ?_
    refine (norm_integral_le_of_norm_le
      ((integrable_of_continuous (map_continuous ξ).norm).const_mul ‖k‖)
      (.of_forall fun r => (k (t, r)).le_of_opNorm_le (k.norm_coe_le_norm _) _)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_norm_le ξ) (norm_nonneg k)

/-- The values of the operator of a kernel. -/
theorem preKernelOp_apply (k : C(G × G, K →L[ℂ] K)) (ξ : PreL2 G K) (t : G) :
    preKernelOp k ξ t = ∫ r, k (t, r) (ξ r) ∂probHaar G := rfl

/-- The operator of a kernel is bounded by the supremum of the kernel. -/
theorem norm_preKernelOp_le (k : C(G × G, K →L[ℂ] K)) : ‖preKernelOp k‖ ≤ ‖k‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg k) _

variable [CompleteSpace K]

/-- The order of two integrals of a continuous function over the group can be changed. -/
theorem integral_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : G → G → E}
    (hF : Continuous F.uncurry) :
    ∫ t, ∫ r, F t r ∂probHaar G ∂probHaar G = ∫ r, ∫ t, F t r ∂probHaar G ∂probHaar G :=
  integral_integral_swap_of_hasCompactSupport hF (HasCompactSupport.of_compactSpace _)

/-- The operator of the composite of two kernels is the composite of their operators. -/
theorem preKernelOp_comp {k l m : C(G × G, K →L[ℂ] K)}
    (h : ∀ t r, m (t, r) = ∫ s, k (t, s) * l (s, r) ∂probHaar G) (ξ : PreL2 G K) :
    preKernelOp m ξ = preKernelOp k (preKernelOp l ξ) := by
  refine DFunLike.ext _ _ fun t => ?_
  have h₁ : ∀ r, m (t, r) (ξ r) = ∫ s, k (t, s) (l (s, r) (ξ r)) ∂probHaar G := fun r => by
    rw [h, ContinuousLinearMap.integral_apply (integrable_of_continuous (by fun_prop))]
    rfl
  have h₂ : ∀ s, k (t, s) (preKernelOp l ξ s) = ∫ r, k (t, s) (l (s, r) (ξ r)) ∂probHaar G :=
    fun s => ((k (t, s)).integral_comp_comm (integrable_kernel l ξ s)).symm
  rw [preKernelOp_apply, preKernelOp_apply]
  simp only [h₁, h₂]
  exact integral_swap (F := fun r s => k (t, s) (l (s, r) (ξ r)))
    (((map_continuous k).comp (continuous_const.prodMk continuous_snd)).clm_apply
      (((map_continuous l).comp (continuous_snd.prodMk continuous_fst)).clm_apply
        ((map_continuous ξ).comp continuous_fst)))

/-- The operator of the adjoint kernel is the adjoint operator. -/
theorem inner_preKernelOp {k k' : C(G × G, K →L[ℂ] K)} (h : ∀ t r, k' (t, r) = star (k (r, t)))
    (ξ η : PreL2 G K) : inner ℂ (preKernelOp k' ξ) η = inner ℂ ξ (preKernelOp k η) := by
  have h₁ : ∀ t, inner ℂ (preKernelOp k' ξ t) (η t) =
      ∫ r, inner ℂ (ξ r) (k (r, t) (η t)) ∂probHaar G := fun t => by
    rw [preKernelOp_apply, ← inner_conj_symm, ← integral_inner (integrable_kernel k' ξ t),
      ← integral_conj]
    refine integral_congr_ae (.of_forall fun r => ?_)
    simp only [inner_conj_symm]
    rw [h, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have h₂ : ∀ r, inner ℂ (ξ r) (preKernelOp k η r) =
      ∫ t, inner ℂ (ξ r) (k (r, t) (η t)) ∂probHaar G := fun r =>
    (integral_inner (integrable_kernel k η r) _).symm
  rw [preL2_inner, preL2_inner]
  simp only [h₁, h₂]
  exact integral_swap (F := fun t r => inner ℂ (ξ r) (k (r, t) (η t)))
    (((map_continuous ξ).comp continuous_snd).inner
      (((map_continuous k).comp (continuous_snd.prodMk continuous_fst)).clm_apply
        ((map_continuous η).comp continuous_fst)))

/-- The operator `ξ ↦ ∫ k(·, r) ξ(r) dr` of a continuous kernel on the square integrable
functions. -/
def kernelOp (k : C(G × G, K →L[ℂ] K)) : L2 G K →L[ℂ] L2 G K :=
  (preKernelOp k).completion

omit [CompleteSpace K] in
/-- The value of the operator at a continuous function. -/
@[simp]
theorem kernelOp_coe (k : C(G × G, K →L[ℂ] K)) (ξ : PreL2 G K) :
    kernelOp k (ξ : L2 G K) = (preKernelOp k ξ : PreL2 G K) :=
  ContinuousLinearMap.completion_apply_coe _ ξ

omit [CompleteSpace K] in
/-- Operators on the square integrable functions are equal when they agree on continuous
functions. -/
theorem clm_ext {S T : L2 G K →L[ℂ] L2 G K} (h : ∀ ξ : PreL2 G K, S (ξ : L2 G K) = T ξ) : S = T :=
  ContinuousLinearMap.ext fun x => by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq S.continuous T.continuous
    | ih ξ => exact h ξ

omit [CompleteSpace K] in
/-- The operator is additive in the kernel. -/
theorem kernelOp_add (k l : C(G × G, K →L[ℂ] K)) : kernelOp (k + l) = kernelOp k + kernelOp l :=
  clm_ext fun ξ => by
    rw [add_apply, kernelOp_coe, kernelOp_coe, kernelOp_coe,
      ← Completion.coe_add]
    congr 1
    refine DFunLike.ext _ _ fun t => ?_
    exact integral_add (integrable_kernel k ξ t) (integrable_kernel l ξ t)

omit [CompleteSpace K] in
/-- The operator is linear in the kernel. -/
theorem kernelOp_smul (c : ℂ) (k : C(G × G, K →L[ℂ] K)) : kernelOp (c • k) = c • kernelOp k :=
  clm_ext fun ξ => by
    rw [smul_apply, kernelOp_coe, kernelOp_coe, ← Completion.coe_smul]
    congr 1
    refine DFunLike.ext _ _ fun t => ?_
    exact integral_smul c _

omit [CompleteSpace K] in
/-- The operator of a kernel is bounded by the supremum of the kernel. -/
theorem norm_kernelOp_le (k : C(G × G, K →L[ℂ] K)) : ‖kernelOp k‖ ≤ ‖k‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg k) fun x => by
    induction x using Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih ξ =>
      rw [kernelOp_coe, Completion.norm_coe, Completion.norm_coe]
      exact (preKernelOp k).le_of_opNorm_le (norm_preKernelOp_le k) ξ

/-- **The operator of the composite of two kernels** is the product of their operators. -/
theorem kernelOp_mul {k l m : C(G × G, K →L[ℂ] K)}
    (h : ∀ t r, m (t, r) = ∫ s, k (t, s) * l (s, r) ∂probHaar G) :
    kernelOp m = kernelOp k * kernelOp l :=
  clm_ext fun ξ => by
    rw [mul_apply_eq_comp, kernelOp_coe, kernelOp_coe, kernelOp_coe, preKernelOp_comp h]

/-- **The operator of the adjoint kernel** is the adjoint operator. -/
theorem star_kernelOp {k k' : C(G × G, K →L[ℂ] K)} (h : ∀ t r, k' (t, r) = star (k (r, t))) :
    kernelOp k' = star (kernelOp k) := by
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih ξ η => rw [kernelOp_coe, kernelOp_coe, Completion.inner_coe, Completion.inner_coe,
      inner_preKernelOp h]

omit [CompleteSpace K] in
/-- A continuous function with norm zero vanishes. -/
theorem apply_eq_zero_of_norm_eq_zero {ξ : PreL2 G K} (h : ‖ξ‖ = 0) (t : G) : ξ t = 0 := by
  have h₁ : ∫ t, ‖ξ t‖ ^ 2 ∂probHaar G = 0 := by rw [← preL2_norm_sq, h, zero_pow two_ne_zero]
  have h₂ := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg ‖ξ t‖)
    (integrable_of_continuous ((map_continuous ξ).norm.pow 2))).1 h₁
  have h₃ := congrFun (Continuous.ae_eq_iff_eq (probHaar G) ((map_continuous ξ).norm.pow 2)
    continuous_const |>.1 h₂) t
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h₃)

/-- A kernel is zero when its operator is. -/
theorem eq_zero_of_kernelOp_eq_zero {k : C(G × G, K →L[ℂ] K)} (h : kernelOp k = 0) : k = 0 := by
  refine ContinuousMap.ext fun ⟨t, r⟩ => ?_
  rw [ContinuousMap.zero_apply, ← star_eq_zero]
  refine ContinuousLinearMap.ext fun w => ?_
  let ξ : PreL2 G K := (⟨fun r => star (k (t, r)) w,
    ((map_continuous k).comp (Continuous.prodMk_right t)).star.clm_apply continuous_const⟩ :
      C(G, K))
  have h₁ : preKernelOp k ξ t = 0 := by
    refine apply_eq_zero_of_norm_eq_zero ?_ t
    rw [← Completion.norm_coe, ← kernelOp_coe, h]
    simp
  refine apply_eq_zero_of_norm_eq_zero (ξ := ξ) ?_ r
  have h₂ : inner ℂ ξ ξ = inner ℂ w (preKernelOp k ξ t) := by
    rw [preL2_inner, preKernelOp_apply, ← integral_inner (integrable_kernel k ξ t)]
    refine integral_congr_ae (.of_forall fun r => ?_)
    exact ContinuousLinearMap.adjoint_inner_left (k (t, r)) _ w
  rw [h₁, inner_zero_right] at h₂
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h₂, map_zero, Real.sqrt_zero]

end FurtherNotions.CrossedProduct
