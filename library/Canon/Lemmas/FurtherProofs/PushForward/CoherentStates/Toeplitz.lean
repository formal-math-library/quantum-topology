/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.LineQuantization
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Toeplitz matrices with values in a Banach algebra

Two finite families of continuous functions on a compact space that are dual to each other for a
measure give a projection of the functions with values in a Banach algebra `R`, whose kernel is the
sum of the products of the functions of the two families.  A function with values in `R` has a
matrix over `R`, that of its product followed by the projection.  In the norm of operators the
matrix of a function is bounded by the kernel, and the matrix of a product is close to the product
of the matrices when the second function varies little where the kernel is large.

## Main results

* `KTheory.DualFrame`: the two families.
* `KTheory.DualFrame.toeplitz`: the matrix of a function.
* `KTheory.DualFrame.isNormRepresentation_operator`: matrices as operators on functions.
* `KTheory.DualFrame.norm_operator_toeplitz_le`: the matrix of a function is bounded.
* `KTheory.DualFrame.norm_operator_toeplitz_mul_sub_le`: it is almost multiplicative.
-/

open Matrix MeasureTheory
open scoped Matrix.Norms.Operator

namespace KTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {J : Type*}
  [DecidableEq J]

/-- Two families of continuous functions that are dual to each other for the measure. -/
structure DualFrame (μ : Measure X) (J : Type*) [DecidableEq J] where
  /-- The functions of the first family. -/
  vec : J → C(X, ℂ)
  /-- The functions of the second family. -/
  form : J → C(X, ℂ)
  /-- The families are dual to each other. -/
  integral_vec_mul_form : ∀ k l, ∫ ξ, vec k ξ * form l ξ ∂μ = (1 : Matrix J J ℂ) k l

namespace DualFrame

/-- A continuous function on a compact space is integrable. -/
theorem integrable_of_continuous [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable (F : DualFrame μ J) {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

/-- The matrix of a function. -/
noncomputable def toeplitz (f : C(X, R)) : Matrix J J R :=
  Matrix.of fun k l => ∫ ξ, (F.vec k ξ * F.form l ξ) • f ξ ∂μ

/-- The entries of the matrix of a function. -/
theorem toeplitz_apply (f : C(X, R)) (k l : J) :
    F.toeplitz f k l = ∫ ξ, (F.vec k ξ * F.form l ξ) • f ξ ∂μ := rfl

/-- The integrand of an entry is integrable. -/
theorem integrable_entry [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] (f : C(X, R))
    (k l : J) : Integrable (fun ξ => (F.vec k ξ * F.form l ξ) • f ξ) μ :=
  integrable_of_continuous (((F.vec k).continuous.mul (F.form l).continuous).smul f.continuous)

/-- The matrix of a constant is the constant. -/
theorem toeplitz_const [CompleteSpace R] (r : R) :
    F.toeplitz (ContinuousMap.const X r) = Matrix.diagonal fun _ => r := by
  ext k l
  rw [toeplitz_apply]
  simp only [ContinuousMap.const_apply, integral_smul_const, F.integral_vec_mul_form,
    Matrix.one_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- The matrices commute with continuous algebra maps. -/
theorem map_toeplitz [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] {S : Type*} [NormedRing S]
    [NormedAlgebra ℂ S] [CompleteSpace R] [CompleteSpace S] (τ : R →ₐ[ℂ] S) (hτ : Continuous τ)
    (f : C(X, R)) :
    (F.toeplitz f).map τ = F.toeplitz ⟨fun ξ => τ (f ξ), hτ.comp f.continuous⟩ := by
  ext k l
  refine (ContinuousLinearMap.integral_comp_comm (⟨τ.toLinearMap, hτ⟩ : R →L[ℂ] S)
    (F.integrable_entry f k l)).symm.trans ?_
  exact integral_congr_ae (.of_forall fun ξ => map_smul τ _ _)

/-- The matrix of a function between scalar matrices, which act on the two families. -/
theorem map_mul_toeplitz_mul_map [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] [Fintype J]
    (A B : Matrix J J ℂ) (f : C(X, R)) (k l : J) :
    (A.map (algebraMap ℂ R) * F.toeplitz f * B.map (algebraMap ℂ R)) k l =
      ∫ ξ, ((∑ i, A k i * F.vec i ξ) * ∑ j, F.form j ξ * B j l) • f ξ ∂μ := by
  have h : ∀ i j, Integrable (fun ξ => (A k i * F.vec i ξ * (F.form j ξ * B j l)) • f ξ) μ :=
    fun i j => integrable_of_continuous (((continuous_const.mul (F.vec i).continuous).mul
      ((F.form j).continuous.mul continuous_const)).smul f.continuous)
  simp only [Finset.sum_mul_sum, Finset.sum_smul]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h i j]
  simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => h i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toeplitz_apply, ← Algebra.commutes, ← mul_assoc, ← map_mul, ← Algebra.smul_def,
    ← integral_smul]
  refine integral_congr_ae (.of_forall fun ξ => (smul_smul _ _ _).trans ?_)
  exact congrArg (· • f ξ) (by ring)

variable [Fintype J]

/-- The kernel of the projection. -/
noncomputable def kernel (ξ η : X) : ℂ := ∑ k, F.form k ξ * F.vec k η

variable [CompactSpace X]

/-- The function of a vector of coefficients. -/
noncomputable def eval : (J → R) →L[ℂ] C(X, R) :=
  LinearMap.mkContinuous
    { toFun := fun a => ⟨fun ξ => ∑ l, F.form l ξ • a l,
        continuous_finsetSum _ fun l _ => (F.form l).continuous.smul continuous_const⟩
      map_add' := fun a b => by ext ξ; simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => by ext ξ; simp [Finset.smul_sum, smul_comm c] }
    (∑ l, ‖F.form l‖) fun a => by
      refine (ContinuousMap.norm_le _ (mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (norm_nonneg a))).2 fun ξ => ?_
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [norm_smul]
      exact mul_le_mul ((F.form l).norm_coe_le_norm ξ) (norm_le_pi_norm a l) (norm_nonneg _)
        (norm_nonneg _)

/-- The values of the function of a vector. -/
theorem eval_apply (a : J → R) (ξ : X) : F.eval a ξ = ∑ l, F.form l ξ • a l := rfl

variable [BorelSpace X] [IsFiniteMeasure μ]

/-- The coefficients of a function. -/
noncomputable def coeff : C(X, R) →L[ℂ] J → R :=
  ContinuousLinearMap.pi fun k => LinearMap.mkContinuous
    { toFun := fun u => ∫ ξ, F.vec k ξ • u ξ ∂μ
      map_add' := fun u v => by
        simp only [ContinuousMap.add_apply, smul_add]
        exact integral_add
          (integrable_of_continuous ((F.vec k).continuous.smul u.continuous))
          (integrable_of_continuous ((F.vec k).continuous.smul v.continuous))
      map_smul' := fun c u => by
        simp only [ContinuousMap.smul_apply, smul_comm _ c, integral_smul, RingHom.id_apply] }
    (‖F.vec k‖ * μ.real Set.univ) fun u => by
      refine (norm_integral_le_of_norm_le_const (C := ‖F.vec k‖ * ‖u‖)
        (.of_forall fun ξ => ?_)).trans_eq (by ring)
      rw [norm_smul]
      exact mul_le_mul ((F.vec k).norm_coe_le_norm ξ) (u.norm_coe_le_norm ξ) (norm_nonneg _)
        (norm_nonneg _)

omit [Fintype J] in
/-- The value of a coefficient. -/
theorem coeff_apply (u : C(X, R)) (k : J) : F.coeff u k = ∫ ξ, F.vec k ξ • u ξ ∂μ := rfl

/-- The value at a point of the projection of a function, by the kernel. -/
theorem eval_coeff_apply (u : C(X, R)) (ξ : X) :
    F.eval (F.coeff u) ξ = ∫ η, F.kernel ξ η • u η ∂μ := by
  simp only [eval_apply, coeff_apply, ← integral_smul, smul_smul]
  rw [← integral_finsetSum (f := fun k η => (F.form k ξ * F.vec k η) • u η) _ fun k _ =>
    integrable_of_continuous ((continuous_const.mul (F.vec k).continuous).smul u.continuous)]
  simp only [← Finset.sum_smul, kernel]

variable [CompleteSpace R]

/-- The coefficients of the function of a vector are its coordinates. -/
theorem coeff_eval (a : J → R) : F.coeff (F.eval a) = a := by
  funext k
  simp only [coeff_apply, eval_apply, Finset.smul_sum, smul_smul]
  rw [integral_finsetSum (f := fun l ξ => (F.vec k ξ * F.form l ξ) • a l) _ fun l _ =>
    integrable_of_continuous
      (((F.vec k).continuous.mul (F.form l).continuous).smul continuous_const)]
  simp only [integral_smul_const, F.integral_vec_mul_form, Matrix.one_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The action of the matrix of a function on a vector. -/
theorem toeplitz_mulVec (f : C(X, R)) (a : J → R) :
    F.toeplitz f *ᵥ a = F.coeff (f * F.eval a) := by
  funext k
  simp only [mulVec, dotProduct, toeplitz_apply, coeff_apply, ContinuousMap.mul_apply, eval_apply,
    Finset.mul_sum, Finset.smul_sum]
  rw [integral_finsetSum (f := fun l ξ => F.vec k ξ • (f ξ * F.form l ξ • a l)) _ fun l _ =>
    integrable_of_continuous ((F.vec k).continuous.smul
      (f.continuous.mul ((F.form l).continuous.smul continuous_const)))]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine (ContinuousLinearMap.integral_comp_comm ((ContinuousLinearMap.mul ℂ R).flip (a l))
    (integrable_of_continuous
      (((F.vec k).continuous.mul (F.form l).continuous).smul f.continuous))).symm.trans ?_
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp [mul_smul]

attribute [local instance 2000] matrixNormTopology

omit [CompleteSpace R] in
/-- The operator on functions of one matrix, through the projection. -/
noncomputable def toOperator (b : Matrix J J R) : C(X, R) →L[ℂ] C(X, R) :=
  F.eval.comp (ContinuousLinearMap.comp
    (⟨{ toFun := fun v => b *ᵥ v
        map_add' := fun v w => b.mulVec_add v w
        map_smul' := fun (c : ℂ) v => b.mulVec_smul c v },
      Continuous.matrix_mulVec continuous_const continuous_id⟩ : (J → R) →L[ℂ] J → R) F.coeff)

omit [CompleteSpace R] in
/-- The values of the operator of a matrix. -/
theorem toOperator_apply (b : Matrix J J R) (u : C(X, R)) :
    F.toOperator b u = F.eval (b *ᵥ F.coeff u) := rfl

omit [CompleteSpace R] in
/-- The operator of a matrix is bounded by the matrix. -/
theorem norm_toOperator_le (b : Matrix J J R) :
    ‖F.toOperator b‖ ≤ ‖(F.eval : (J → R) →L[ℂ] C(X, R))‖ *
      ‖(F.coeff : C(X, R) →L[ℂ] J → R)‖ * ‖b‖ := by
  have h₁ := norm_nonneg (F.eval : (J → R) →L[ℂ] C(X, R))
  have h₂ := norm_nonneg (F.coeff : C(X, R) →L[ℂ] J → R)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [toOperator_apply]
  refine (F.eval.le_opNorm (b *ᵥ F.coeff u)).trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Matrix.linfty_opNorm_mulVec b _).trans ?_) h₁
  refine (mul_le_mul_of_nonneg_left (F.coeff.le_opNorm u) (norm_nonneg b)).trans_eq ?_
  ring

omit [CompleteSpace R] in
/-- Matrices as operators on functions. -/
noncomputable def operator : Matrix J J R →L[ℂ] (C(X, R) →L[ℂ] C(X, R)) where
  toFun := F.toOperator
  map_add' b c := ContinuousLinearMap.ext fun u => by simp [toOperator_apply, Matrix.add_mulVec]
  map_smul' z b := ContinuousLinearMap.ext fun u => by
    simp [toOperator_apply, Matrix.smul_mulVec]
  cont := by
    let L : Matrix J J R →ₗ[ℂ] C(X, R) →L[ℂ] C(X, R) :=
      { toFun := F.toOperator
        map_add' := fun b c => ContinuousLinearMap.ext fun u => by
          simp [toOperator_apply, Matrix.add_mulVec]
        map_smul' := fun z b => ContinuousLinearMap.ext fun u => by
          simp [toOperator_apply, Matrix.smul_mulVec] }
    exact AddMonoidHomClass.continuous_of_bound L _ F.norm_toOperator_le

omit [CompleteSpace R] in
/-- The values of the operator of a matrix. -/
theorem operator_apply (b : Matrix J J R) (u : C(X, R)) :
    F.operator b u = F.eval (b *ᵥ F.coeff u) := rfl

/-- The operators form a norm representation of the matrix algebra. -/
theorem isNormRepresentation_operator :
    IsNormRepresentation (M := Matrix J J R) (T := C(X, R) →L[ℂ] C(X, R)) F.operator := by
  refine ⟨fun a b => ContinuousLinearMap.ext fun u => ?_,
    ∑ _ : J, ∑ l : J, ‖(F.coeff : C(X, R) →L[ℂ] J → R)‖ * ‖F.eval (Pi.single l (1 : R))‖,
    by positivity, fun a => ?_⟩
  · rw [mul_apply_eq_comp, operator_apply, operator_apply, operator_apply, coeff_eval,
      mulVec_mulVec]
  · refine (norm_matrix_le_sum a).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    have h : a k l = F.coeff (F.operator a (F.eval (Pi.single l (1 : R)))) k := by
      rw [operator_apply, coeff_eval, coeff_eval]
      simp
    rw [h, mul_assoc, mul_comm ‖F.eval _‖]
    exact (norm_le_pi_norm _ k).trans ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)))

/-- The operator of the matrix of a function is the compression of the multiplication by it. -/
theorem operator_toeplitz (f u : C(X, R)) :
    F.operator (F.toeplitz f) u = F.eval (F.coeff (f * F.eval (F.coeff u))) := by
  rw [operator_apply, toeplitz_mulVec]

omit [CompleteSpace R] [BorelSpace X] [IsFiniteMeasure μ] [CompactSpace X] in
/-- The kernel is continuous in the second variable. -/
theorem continuous_kernel (ξ : X) : Continuous (F.kernel ξ) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (F.vec k).continuous

omit [CompleteSpace R] in
/-- The projection is bounded by the integrals of the kernel. -/
theorem norm_eval_coeff_le {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ ξ, ∫ η, ‖F.kernel ξ η‖ ∂μ ≤ C)
    (u : C(X, R)) : ‖F.eval (F.coeff u)‖ ≤ C * ‖u‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun ξ => ?_
  rw [eval_coeff_apply]
  refine (norm_integral_le_of_norm_le
    ((integrable_of_continuous (F.continuous_kernel ξ).norm).mul_const ‖u‖)
    (.of_forall fun η => ?_)).trans ?_
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm η) (norm_nonneg _)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg u)

/-- The matrix of a function is bounded. -/
theorem norm_operator_toeplitz_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ ξ, ∫ η, ‖F.kernel ξ η‖ ∂μ ≤ C) (f : C(X, R)) :
    ‖F.operator (F.toeplitz f)‖ ≤ C ^ 2 * ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [operator_toeplitz]
  calc _ ≤ C * (‖f‖ * (C * ‖u‖)) := (F.norm_eval_coeff_le hC0 hC _).trans
        (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
          (F.norm_eval_coeff_le hC0 hC u) (norm_nonneg f))) hC0)
    _ = _ := by ring

/-- The matrix of a product is close to the product of the matrices. -/
theorem norm_operator_toeplitz_mul_sub_le {C δ : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ ξ, ∫ η, ‖F.kernel ξ η‖ ∂μ ≤ C) (hδ0 : 0 ≤ δ) (f g : C(X, R))
    (hδ : ∀ ξ, ∫ η, ‖F.kernel ξ η‖ * ‖g η - g ξ‖ ∂μ ≤ δ) :
    ‖F.operator (F.toeplitz f * F.toeplitz g - F.toeplitz (f * g))‖ ≤ C ^ 2 * ‖f‖ * δ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun s => ?_
  set u := F.eval (F.coeff s) with hu
  have huu : F.eval (F.coeff u) = u := by rw [hu, coeff_eval]
  have key : ‖F.eval (F.coeff (g * u)) - g * u‖ ≤ δ * ‖u‖ := by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun ξ => ?_
    have h₁ : (g * u) ξ = ∫ η, F.kernel ξ η • (g ξ * u η) ∂μ := by
      rw [ContinuousMap.mul_apply]
      conv_lhs => rw [← huu, eval_coeff_apply]
      refine (ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.mul ℂ R (g ξ))
        (integrable_of_continuous ((F.continuous_kernel ξ).smul u.continuous))).symm.trans ?_
      exact integral_congr_ae (.of_forall fun η => by simp)
    rw [ContinuousMap.sub_apply, h₁, eval_coeff_apply, ← integral_sub
      (f := fun η => F.kernel ξ η • (g * u) η) (g := fun η => F.kernel ξ η • (g ξ * u η))
      (integrable_of_continuous ((F.continuous_kernel ξ).smul (g * u).continuous))
      (integrable_of_continuous ((F.continuous_kernel ξ).smul
        (continuous_const.mul u.continuous)))]
    have hint : Integrable (fun η => ‖F.kernel ξ η‖ * ‖g η - g ξ‖) μ := integrable_of_continuous
      ((F.continuous_kernel ξ).norm.mul (g.continuous.sub continuous_const).norm)
    refine (norm_integral_le_of_norm_le (hint.mul_const ‖u‖) (.of_forall fun η => ?_)).trans ?_
    · rw [← smul_sub, ContinuousMap.mul_apply, ← sub_mul, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm η) (norm_nonneg _))) (norm_nonneg _)
    · rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hδ ξ) (norm_nonneg u)
  have hrw : F.operator (F.toeplitz f * F.toeplitz g - F.toeplitz (f * g)) s =
      F.eval (F.coeff (f * (F.eval (F.coeff (g * u)) - g * u))) := by
    rw [map_sub, _root_.sub_apply, operator_toeplitz, operator_apply,
      ← mulVec_mulVec, toeplitz_mulVec, toeplitz_mulVec, mul_sub, map_sub, map_sub, mul_assoc]
  rw [hrw]
  calc _ ≤ C * (‖f‖ * (δ * (C * ‖s‖))) := (F.norm_eval_coeff_le hC0 hC _).trans
        (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
          (key.trans (mul_le_mul_of_nonneg_left (F.norm_eval_coeff_le hC0 hC s) hδ0))
          (norm_nonneg f))) hC0)
    _ = _ := by ring

end DualFrame

end KTheory
