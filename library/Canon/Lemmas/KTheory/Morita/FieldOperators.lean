/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.StrongFamily
import Canon.Lemmas.FurtherNotions.CrossedProduct.KernelOperators

/-!
# Fields of unitary operators on a compact group

A strongly continuous family of unitary operators of a Hilbert space `K`, indexed by a compact group
`G`, acts on the square integrable functions from `G` to `K` point by point.

## Main definitions

* `KTheory.fieldOp`: the operator of a field.
* `KTheory.leftTranslation`: the translations of the square integrable functions.

## Main results

* `KTheory.isStrongOn_fieldOp`: the operators of a continuous family of fields.
-/

open MeasureTheory UniformSpace FurtherNotions.CrossedProduct
open scoped Topology

noncomputable section

namespace KTheory

variable {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem completion_completion {A B : PreL2 G K →L[ℂ] PreL2 G K} (h : ∀ ξ, A (B ξ) = ξ)
    (x : L2 G K) : A.completion (B.completion x) = x := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (A.completion.continuous.comp B.completion.continuous) continuous_id
  | ih ξ =>
    rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe, h]

/-- An isometry of the continuous functions, as a unitary operator of the square integrable ones. -/
def completionUnitary [CompleteSpace K] (A : PreL2 G K ≃ₗᵢ[ℂ] PreL2 G K) :
    unitary (L2 G K →L[ℂ] L2 G K) :=
  let e : L2 G K ≃ₗ[ℂ] L2 G K := .ofLinearMap
    (A : PreL2 G K →L[ℂ] PreL2 G K).completion.toLinearMap
    (A.symm : PreL2 G K →L[ℂ] PreL2 G K).completion.toLinearMap
    (LinearMap.ext (completion_completion A.apply_symm_apply))
    (LinearMap.ext (completion_completion A.symm_apply_apply))
  Unitary.linearIsometryEquiv.symm ⟨e, fun x => by
    change ‖(A : PreL2 G K →L[ℂ] PreL2 G K).completion x‖ = ‖x‖
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih ξ =>
      rw [ContinuousLinearMap.completion_apply_coe, Completion.norm_coe, Completion.norm_coe]
      exact A.norm_map ξ⟩

theorem completionUnitary_coe [CompleteSpace K] (A : PreL2 G K ≃ₗᵢ[ℂ] PreL2 G K) (ξ : PreL2 G K) :
    (completionUnitary A : L2 G K →L[ℂ] L2 G K) (ξ : L2 G K) = (A ξ : PreL2 G K) :=
  ContinuousLinearMap.completion_apply_coe (A : PreL2 G K →L[ℂ] PreL2 G K) ξ

/-- Unitary operators that agree on the continuous functions are equal. -/
theorem unitary_ext [CompleteSpace K] {u w : unitary (L2 G K →L[ℂ] L2 G K)}
    (h : ∀ ξ : PreL2 G K, (u : L2 G K →L[ℂ] L2 G K) (ξ : L2 G K) = (w : L2 G K →L[ℂ] L2 G K) ξ) :
    u = w :=
  Subtype.ext (clm_ext h)

theorem preL2_norm_congr {ξ η : PreL2 G K} (h : ∀ g, ‖ξ g‖ = ‖η g‖) : ‖ξ‖ = ‖η‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp only [preL2_norm_sq, h]

variable [CompleteSpace K]

/-- The values of a field of unitary operators at a continuous function. -/
def fieldApply {U : G → unitary (K →L[ℂ] K)} (hU : IsStrongOn U Set.univ) (ξ : PreL2 G K) :
    PreL2 G K :=
  (⟨fun g => (U g : K →L[ℂ] K) (ξ g),
    continuousOn_univ.1 (hU.continuousOn_apply (map_continuous ξ).continuousOn)⟩ : C(G, K))

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem fieldApply_apply {U : G → unitary (K →L[ℂ] K)} (hU : IsStrongOn U Set.univ) (ξ : PreL2 G K)
    (g : G) : fieldApply hU ξ g = (U g : K →L[ℂ] K) (ξ g) := rfl

/-- **The operator of a field** of unitary operators on the square integrable functions. -/
def fieldOp {U : G → unitary (K →L[ℂ] K)} (hU : IsStrongOn U Set.univ) :
    unitary (L2 G K →L[ℂ] L2 G K) :=
  completionUnitary
    { toFun := fieldApply hU
      invFun := fieldApply hU.star
      map_add' := fun ξ η => DFunLike.ext _ _ fun g => map_add (U g : K →L[ℂ] K) (ξ g) (η g)
      map_smul' := fun c ξ => DFunLike.ext _ _ fun g => map_smul (U g : K →L[ℂ] K) c (ξ g)
      left_inv := fun ξ => DFunLike.ext _ _ fun g => by
        rw [fieldApply_apply, fieldApply_apply, ← mul_apply_eq_comp, ← Submonoid.coe_mul,
          Unitary.star_mul_self]
        rfl
      right_inv := fun ξ => DFunLike.ext _ _ fun g => by
        rw [fieldApply_apply, fieldApply_apply, ← mul_apply_eq_comp, ← Submonoid.coe_mul,
          Unitary.mul_star_self]
        rfl
      norm_map' := fun ξ => preL2_norm_congr fun g => Unitary.norm_map (U g) (ξ g) }

theorem fieldOp_coe {U : G → unitary (K →L[ℂ] K)} (hU : IsStrongOn U Set.univ) (ξ : PreL2 G K) :
    (fieldOp hU : L2 G K →L[ℂ] L2 G K) (ξ : L2 G K) = (fieldApply hU ξ : PreL2 G K) :=
  completionUnitary_coe _ ξ

/-- The operator of a product of fields. -/
theorem fieldOp_mul {U W : G → unitary (K →L[ℂ] K)} (hU : IsStrongOn U Set.univ)
    (hW : IsStrongOn W Set.univ) : fieldOp (hU.mul hW) = fieldOp (G := G) hU * fieldOp hW :=
  unitary_ext fun ξ => by
    rw [Submonoid.coe_mul, mul_apply_eq_comp, fieldOp_coe, fieldOp_coe, fieldOp_coe]
    rfl

/-- The operator of a product of fields, for three given fields. -/
theorem fieldOp_eq_mul {U V W : G → unitary (K →L[ℂ] K)} (hU : IsStrongOn U Set.univ)
    (hV : IsStrongOn V Set.univ) (hW : IsStrongOn W Set.univ) (h : ∀ g, U g = V g * W g) :
    fieldOp hU = fieldOp (G := G) hV * fieldOp hW := by
  rw [← fieldOp_mul]
  congr 1
  exact funext h

/-- The operator of the field of adjoints. -/
theorem fieldOp_star {U : G → unitary (K →L[ℂ] K)} (hU : IsStrongOn U Set.univ) :
    fieldOp hU.star = star (fieldOp (G := G) hU) := by
  have h : fieldOp hU.star * fieldOp (G := G) hU = 1 := unitary_ext fun ξ => by
    rw [← fieldOp_mul, fieldOp_coe, OneMemClass.coe_one, one_apply_eq_self]
    congr 1
    exact DFunLike.ext _ _ fun g => by
      rw [fieldApply_apply, Unitary.star_mul_self]
      rfl
  rw [← mul_one (fieldOp hU.star), ← Unitary.mul_star_self (fieldOp hU), ← mul_assoc, h, one_mul]

/-- A phase goes through to the operator. -/
theorem fieldOp_eq_phase_mul {U W : G → unitary (K →L[ℂ] K)} (hU : IsStrongOn U Set.univ)
    (hW : IsStrongOn W Set.univ) {θ : UnitAddCircle} (h : ∀ g, W g = phase θ * U g) :
    fieldOp hW = phase θ * fieldOp (G := G) hU :=
  unitary_ext fun ξ => by
    rw [coe_phase_mul, smul_apply, fieldOp_coe, fieldOp_coe, ← Completion.coe_smul]
    congr 1
    exact DFunLike.ext _ _ fun g => by
      rw [fieldApply_apply, h, coe_phase_mul]
      rfl

omit [CompleteSpace K] in
/-- Uniform convergence of continuous functions implies convergence in the square mean. -/
theorem continuous_toL2 :
    Continuous fun ξ : C(G, K) => ((show PreL2 G K from ξ : PreL2 G K) : L2 G K) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun ξ η => ?_).continuous
  rw [dist_eq_norm, ← Completion.coe_sub, Completion.norm_coe, NNReal.coe_one, one_mul,
    dist_eq_norm]
  exact preL2_norm_le (norm_nonneg _) fun t => (ξ - η).norm_coe_le_norm t

omit [CompleteSpace K] in
/-- Continuous functions that depend continuously on a parameter. -/
theorem continuousOn_coe {Y : Type*} [TopologicalSpace Y] {S : Set Y} {ξ : Y → PreL2 G K}
    (h : ContinuousOn (fun q : Y × G => ξ q.1 q.2) (S ×ˢ Set.univ)) :
    ContinuousOn (fun y => (ξ y : L2 G K)) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  let F : C(S × G, K) := ⟨fun q => ξ q.1 q.2,
    h.comp_continuous (f := fun q : S × G => ((q.1 : Y), q.2)) (by fun_prop)
      fun q => ⟨q.1.2, Set.mem_univ _⟩⟩
  exact continuous_toL2.comp F.curry.continuous

omit [CompleteSpace K] in
/-- Strong continuity can be tested on the continuous functions. -/
theorem isStrongOn_of_coe {Y : Type*} [TopologicalSpace Y] {S : Set Y}
    {u : Y → unitary (L2 G K →L[ℂ] L2 G K)}
    (h : ∀ ξ : PreL2 G K, ContinuousOn (fun y => (u y : L2 G K →L[ℂ] L2 G K) (ξ : L2 G K)) S) :
    IsStrongOn u S := fun x => by
  refine continuousOn_of_uniform_approx_of_continuousOn fun V hV => ?_
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.1 hV
  obtain ⟨ξ, hξ⟩ := Metric.denseRange_iff.1 Completion.denseRange_coe x ε hε
  refine ⟨_, h ξ, fun y _ => hεV ?_⟩
  rw [dist_eq_norm, ← map_sub, Unitary.norm_map, ← dist_eq_norm]
  exact hξ

/-- **The operators of a continuous family of fields** are strongly continuous. -/
theorem isStrongOn_fieldOp {Y : Type*} [TopologicalSpace Y] {S : Set Y}
    {U : Y → G → unitary (K →L[ℂ] K)} (hU : ∀ y, IsStrongOn (U y) Set.univ)
    (h : IsStrongOn (fun q : Y × G => U q.1 q.2) (S ×ˢ Set.univ)) :
    IsStrongOn (fun y => fieldOp (hU y)) S :=
  isStrongOn_of_coe fun ξ => by
    simp only [fieldOp_coe]
    exact continuousOn_coe
      (h.continuousOn_apply ((map_continuous ξ).comp continuous_snd).continuousOn)

/-- The translate `g ↦ ξ (h⁻¹ g)` of a continuous function. -/
def translateFun (h : G) (ξ : PreL2 G K) : PreL2 G K :=
  (⟨fun g => ξ (h⁻¹ * g), (map_continuous ξ).comp (continuous_const_mul h⁻¹)⟩ : C(G, K))

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [InnerProductSpace ℂ K]
  [CompleteSpace K] in
theorem translateFun_apply (h : G) (ξ : PreL2 G K) (g : G) : translateFun h ξ g = ξ (h⁻¹ * g) := rfl

omit [CompleteSpace K] in
theorem norm_translateFun (h : G) (ξ : PreL2 G K) : ‖translateFun h ξ‖ = ‖ξ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [preL2_norm_sq, preL2_norm_sq]
  exact integral_mul_left_eq_self (fun g => ‖ξ g‖ ^ 2) h⁻¹

variable (G K) in
/-- **The translations** of the square integrable functions: the element `h` takes `ξ` to
`g ↦ ξ (h⁻¹ g)`. -/
def leftTranslation : G →* unitary (L2 G K →L[ℂ] L2 G K) :=
  have hinv : ∀ (h : G) (ξ : PreL2 G K), translateFun h⁻¹ (translateFun h ξ) = ξ := fun h ξ =>
    DFunLike.ext _ _ fun g => by rw [translateFun_apply, translateFun_apply]; simp
  let e : G → PreL2 G K ≃ₗᵢ[ℂ] PreL2 G K := fun h =>
    { toFun := translateFun h
      invFun := translateFun h⁻¹
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := hinv h
      right_inv := fun ξ => by simpa using hinv h⁻¹ ξ
      norm_map' := norm_translateFun h }
  { toFun := fun h => completionUnitary (e h)
    map_one' := unitary_ext fun ξ => by
      rw [completionUnitary_coe, OneMemClass.coe_one, one_apply_eq_self]
      congr 1
      exact DFunLike.ext _ _ fun g => congrArg ξ (by simp)
    map_mul' := fun h k => unitary_ext fun ξ => by
      rw [Submonoid.coe_mul, mul_apply_eq_comp, completionUnitary_coe, completionUnitary_coe,
        completionUnitary_coe]
      congr 1
      exact DFunLike.ext _ _ fun g => congrArg ξ (by simp [mul_assoc]) }

theorem leftTranslation_coe (h : G) (ξ : PreL2 G K) :
    (leftTranslation G K h : L2 G K →L[ℂ] L2 G K) (ξ : L2 G K) = (translateFun h ξ : PreL2 G K) :=
  completionUnitary_coe _ ξ

/-- The translations are strongly continuous. -/
theorem isStrongOn_leftTranslation : IsStrongOn (leftTranslation G K) Set.univ :=
  isStrongOn_of_coe fun ξ => by
    simp only [leftTranslation_coe]
    refine continuousOn_coe (Continuous.continuousOn ?_)
    exact (map_continuous ξ).comp (f := fun q : G × G => q.1⁻¹ * q.2) (by fun_prop)

/-- The translation of the operator of a field. -/
theorem leftTranslation_mul_fieldOp {U W : G → unitary (K →L[ℂ] K)} (hU : IsStrongOn U Set.univ)
    (hW : IsStrongOn W Set.univ) {h : G} (hUW : ∀ g, W g = U (h⁻¹ * g)) :
    leftTranslation G K h * fieldOp hU = fieldOp hW * leftTranslation G K h :=
  unitary_ext fun ξ => by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, mul_apply_eq_comp, mul_apply_eq_comp, fieldOp_coe,
      leftTranslation_coe, leftTranslation_coe, fieldOp_coe]
    congr 1
    exact DFunLike.ext _ _ fun g => by
      rw [translateFun_apply, fieldApply_apply, fieldApply_apply, translateFun_apply, hUW]

end KTheory
