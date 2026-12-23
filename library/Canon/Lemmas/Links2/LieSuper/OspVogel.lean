/-
The split Casimir operator of osp(1|2) in coordinates.
-/
import Canon.Lemmas.Lie.BlockForm
import Canon.Lemmas.Links2.LieSuper.OspOneTwo
import Canon.Lemmas.Links2.LieSuper.SplitCasimir

/-!
# The split Casimir operator of `osp(1|2)`

An invariant form of the Lie superalgebra `osp(1|2)`, and its split Casimir operator on the
supersymmetric square of the adjoint representation, which has dimension `13`, in coordinates.

## Main definitions

* `Published2.LieSuper.ospMetric`: the invariant form with `B(h, h) = 2`.
* `Published2.LieSuper.tensorMatrix`: the matrix of coordinates of a tensor.
* `Published2.LieSuper.superMatrix`: the matrices of the supersymmetric tensors.

## Main results

* `Published2.LieSuper.casimirTensor_flip_eq_sum`, `Published2.LieSuper.dualBasis_smul`: the Casimir
  tensor with the left dual basis, and this basis for a multiple of a form.
* `Published2.LieSuper.tensorMatrix_splitCasimir`, `Published2.LieSuper.aeval_cubic`: the split
  Casimir operator of `osp(1|2)`, and polynomials of degree three in it.
-/

open scoped TensorProduct
open LieSuperalgebraB.Witness Module Polynomial

namespace Published2.LieSuper

/-- The Casimir tensor with the left dual basis, in any basis. -/
theorem casimirTensor_flip_eq_sum {K L I : Type*} [Field K] [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] [Fintype I] [DecidableEq I] {B : LinearMap.BilinForm K L}
    (hB : B.Nondegenerate) (b : Basis I K L) :
    LieAlgebra.casimirTensor B.flip = ∑ i, b i ⊗ₜ[K] B.dualBasis hB b i := by
  have hinj : Function.Injective B.flip := (injective_iff_map_eq_zero _).2 fun y hy =>
    hB.2 y fun x => by simpa using LinearMap.congr_fun hy x
  have hbij : Function.Bijective B.flip := ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hinj⟩
  refine LieAlgebra.tensor_ext_of_lid_rTensor_flip _ hbij fun z => ?_
  rw [LieAlgebra.lid_rTensor_flip_casimirTensor _ hbij]
  simpa using ((B.dualBasis hB b).sum_repr z).symm

/-- The left dual basis for a multiple of a form. -/
theorem dualBasis_smul {K L I : Type*} [Field K] [AddCommGroup L] [Module K L] [Fintype I]
    [DecidableEq I] {B : LinearMap.BilinForm K L} (hB : B.Nondegenerate) {c : K} (hc : c ≠ 0)
    (hB' : (c • B).Nondegenerate) (b : Basis I K L) (i : I) :
    (c • B).dualBasis hB' b i = c⁻¹ • B.dualBasis hB b i := by
  suffices h : (c • B) ((c • B).dualBasis hB' b i) = (c • B) (c⁻¹ • B.dualBasis hB b i) from
    sub_eq_zero.1 (hB'.1 _ fun y => by rw [map_sub, h, sub_self, LinearMap.zero_apply])
  refine b.ext fun j => ?_
  rw [LinearMap.BilinForm.apply_dualBasis_left]
  simp [LinearMap.BilinForm.apply_dualBasis_left, hc]

/-- The value of a product of three linear polynomials at an operator. -/
theorem aeval_mul_mul_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : Module.End K V) (α β γ : K) (v : V) :
    aeval T ((X + C α) * (X + C β) * (X + C γ)) v = T (T (T v)) + (α + β + γ) • T (T v) +
      (α * β + β * γ + γ * α) • T v + (α * β * γ) • v := by
  simp only [map_mul, map_add, aeval_X, aeval_C, Module.End.mul_apply, LinearMap.add_apply,
    Module.algebraMap_end_apply, map_smul, smul_add, smul_smul]
  module

/-- The matrix of coordinates of a tensor. -/
noncomputable def tensorMatrix {n : ℕ} :
    (Fin n → ℚ) ⊗[ℚ] (Fin n → ℚ) →ₗ[ℚ] Matrix (Fin n) (Fin n) ℚ :=
  TensorProduct.lift (LinearMap.mk₂ ℚ Matrix.vecMulVec Matrix.add_vecMulVec
    Matrix.smul_vecMulVec Matrix.vecMulVec_add Matrix.vecMulVec_smul)

theorem tensorMatrix_tmul {n : ℕ} (x y : Fin n → ℚ) :
    tensorMatrix (x ⊗ₜ y) = Matrix.vecMulVec x y :=
  rfl

theorem tensorMatrix_injective {n : ℕ} : Function.Injective (tensorMatrix (n := n)) := by
  intro s t h
  let e := (Pi.basisFun ℚ (Fin n)).tensorProduct (Pi.basisFun ℚ (Fin n))
  have key : ∀ (u : (Fin n → ℚ) ⊗[ℚ] (Fin n → ℚ)) (i j : Fin n),
      e.repr u (i, j) = tensorMatrix u i j := fun u i j => by
    induction u with
    | zero => simp
    | tmul x y => simp [e, tensorMatrix_tmul, Matrix.vecMulVec_apply, mul_comm]
    | add u v hu hv => simp [hu, hv]
  exact e.repr.injective (Finsupp.ext fun p => by rw [key s p.1 p.2, key t p.1 p.2, h])

theorem tensorMatrix_map {n : ℕ} (f f' : Module.End ℚ (Fin n → ℚ))
    (t : (Fin n → ℚ) ⊗[ℚ] (Fin n → ℚ)) : tensorMatrix (TensorProduct.map f f' t) =
      LinearMap.toMatrix' f * tensorMatrix t * (LinearMap.toMatrix' f').transpose := by
  induction t with
  | zero => simp
  | tmul x y =>
    rw [TensorProduct.map_tmul, tensorMatrix_tmul, tensorMatrix_tmul, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul, Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht, mul_add, add_mul]

/-- The invariant form of `osp(1|2)` with the value `2` at `(h, h)`. -/
def ospMetric : LinearMap.BilinForm ℚ (Fin 5 → ℚ) :=
  LinearMap.mk₂ ℚ (fun v w => 2 * (v 0 * w 0) + v 1 * w 2 + v 2 * w 1 + 2 * (v 3 * w 4 - v 4 * w 3))
    (fun v v' w => by simp; ring) (fun c v w => by simp; ring) (fun v w w' => by simp; ring)
    (fun c v w => by simp; ring)

theorem ospMetric_apply (v w : Fin 5 → ℚ) : ospMetric v w =
    2 * (v 0 * w 0) + v 1 * w 2 + v 2 * w 1 + 2 * (v 3 * w 4 - v 4 * w 3) :=
  rfl

theorem isMetrized_ospMetric : (ospOneTwo ℚ).IsMetrized ospMetric where
  nondegenerate := by
    refine ⟨fun v h => ?_, fun w h => ?_⟩
    · have h0 := h ![1, 0, 0, 0, 0]
      have h1 := h ![0, 1, 0, 0, 0]
      have h2 := h ![0, 0, 1, 0, 0]
      have h3 := h ![0, 0, 0, 1, 0]
      have h4 := h ![0, 0, 0, 0, 1]
      simp [ospMetric_apply] at h0 h1 h2 h3 h4
      ext k
      fin_cases k <;> simp [h0, h1, h2, h3, h4]
    · have h0 := h ![1, 0, 0, 0, 0]
      have h1 := h ![0, 1, 0, 0, 0]
      have h2 := h ![0, 0, 1, 0, 0]
      have h3 := h ![0, 0, 0, 1, 0]
      have h4 := h ![0, 0, 0, 0, 1]
      simp [ospMetric_apply] at h0 h1 h2 h3 h4
      ext k
      fin_cases k <;> simp [h0, h1, h2, h3, h4]
  even := fun v hv w hw => by
    have hv := mem_ospPart_zero.1 hv
    have hw := mem_ospPart_one.1 hw
    simp [ospMetric_apply, hv, hw]
  supersymmetric := fun i j v w hv hw => by
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
      simp only [ospOneTwo, mem_ospPart_zero, mem_ospPart_one] at hv hw <;>
      simp [ospMetric_apply, hv, hw, ZMod.val_one] <;> ring
  invariant := fun x y z => by
    simp [ospMetric_apply, ospOneTwo_bracket]
    ring

/-- The homogeneous basis `h`, `e`, `f`, `q₁`, `q₂` of `osp(1|2)`. -/
noncomputable def ospBasis : (ospOneTwo ℚ).HomogeneousBasis (Fin 5) where
  basis := Pi.basisFun ℚ (Fin 5)
  degree := ![0, 0, 0, 1, 1]
  mem_part i := by
    fin_cases i <;> simp [ospOneTwo, mem_ospPart_zero, mem_ospPart_one]

/-- The left dual basis for the invariant form. -/
theorem dualBasis_ospBasis (i : Fin 5) :
    ospMetric.dualBasis isMetrized_ospMetric.nondegenerate ospBasis.basis i =
      (![![1 / 2, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 0, 0, -1 / 2],
        ![0, 0, 0, 1 / 2, 0]] : Fin 5 → Fin 5 → ℚ) i := by
  have hB := isMetrized_ospMetric.nondegenerate
  refine sub_eq_zero.1 (hB.1 _ fun Y => ?_)
  suffices h : ospMetric (ospMetric.dualBasis hB ospBasis.basis i) =
      ospMetric ((![![1 / 2, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 0, 0, -1 / 2],
        ![0, 0, 0, 1 / 2, 0]] : Fin 5 → Fin 5 → ℚ) i) by
    rw [map_sub, h, sub_self, LinearMap.zero_apply]
  refine ospBasis.basis.ext fun j => ?_
  rw [LinearMap.BilinForm.apply_dualBasis_left]
  fin_cases i <;> fin_cases j <;> (simp [ospBasis, ospMetric_apply]; try norm_num)

/-- The matrix of the adjoint action. -/
theorem toMatrix'_ospOneTwo (v : Fin 5 → ℚ) : LinearMap.toMatrix' ((ospOneTwo ℚ).bracket v) =
    !![0, -v 2, v 1, v 4, v 3; -2 * v 1, 2 * v 0, 0, -2 * v 3, 0; 2 * v 2, 0, -2 * v 0, 0, 2 * v 4;
      -v 3, -v 4, 0, v 0, v 1; v 4, 0, -v 3, v 2, -v 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix'_apply, ospOneTwo_bracket]

/-- The matrix of the parity. -/
theorem toMatrix'_parityOperator : LinearMap.toMatrix' (ospOneTwo ℚ).parityOperator =
    !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, -1, 0; 0, 0, 0, 0, -1] := by
  ext i j
  have h := LieSuper.parityOperator_apply_of_mem (ospOneTwo ℚ).part (ospOneTwo ℚ).isCompl
    (ospBasis.mem_part j)
  have hj : ospBasis.basis j = Pi.single j 1 := by simp [ospBasis]
  rw [hj] at h
  rw [LinearMap.toMatrix'_apply, h]
  fin_cases i <;> fin_cases j <;> simp [ospBasis, ZMod.val_one]

/-- The matrices of the supersymmetric tensors, by `13` coordinates. -/
def superMatrix (m : Fin 13 → ℚ) : Matrix (Fin 5) (Fin 5) ℚ :=
  !![m 0, m 1, m 2, m 3, m 4; m 1, m 5, m 6, m 7, m 8; m 2, m 6, m 9, m 10, m 11;
    m 3, m 7, m 10, 0, m 12; m 4, m 8, m 11, -m 12, 0]

/-- The split Casimir operator on the supersymmetric tensors, in coordinates. -/
def superCasimir (m : Fin 13 → ℚ) : Fin 13 → ℚ :=
  ![-2 * m 6 - m 12, 2 * m 1, 2 * m 2, 1 / 2 * m 3 - 3 / 2 * m 8, 1 / 2 * m 4 + 3 / 2 * m 10,
    2 * m 5, -4 * m 0 - 2 * m 6 - 2 * m 12, 2 * m 7, -3 * m 3 - m 8, 2 * m 9, 3 * m 4 - m 10,
    2 * m 11, 1 / 2 * m 0 + 1 / 2 * m 6 - 3 / 2 * m 12]

theorem tensorMatrix_splitCasimir {t : (Fin 5 → ℚ) ⊗[ℚ] (Fin 5 → ℚ)} {m : Fin 13 → ℚ}
    (h : tensorMatrix t = superMatrix m) :
    tensorMatrix (splitCasimir isMetrized_ospMetric (ospOneTwo ℚ).isCompl (ospOneTwo ℚ).bracket
      (ospOneTwo ℚ).bracket t) = superMatrix (superCasimir m) := by
  rw [splitCasimir_eq_sum _ _ _ _ ospBasis, LinearMap.sum_apply, map_sum, Fin.sum_univ_five]
  simp only [tensorMatrix_map, h, dualBasis_ospBasis, LinearMap.toMatrix'_mul, toMatrix'_ospOneTwo]
  have hb : ∀ i, ospBasis.basis i = Pi.single i 1 := fun i => by simp [ospBasis]
  have hd : ospBasis.degree = ![0, 0, 0, 1, 1] := rfl
  simp only [hb, hd]
  simp [superMatrix, superCasimir, ZMod.val_one, toMatrix'_parityOperator]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext k <;> fin_cases k <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_five] <;> ring

theorem tensorMatrix_casimirTensor : tensorMatrix (LieAlgebra.casimirTensor ospMetric.flip) =
    superMatrix ![1 / 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1 / 2] := by
  rw [casimirTensor_flip_eq_sum isMetrized_ospMetric.nondegenerate ospBasis.basis, map_sum,
    Fin.sum_univ_five]
  simp only [tensorMatrix_tmul, dualBasis_ospBasis]
  ext i j
  fin_cases i <;> fin_cases j <;> (simp [superMatrix, ospBasis]; try norm_num)

theorem superMatrix_add (m n : Fin 13 → ℚ) :
    superMatrix (m + n) = superMatrix m + superMatrix n := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [superMatrix, add_comm]

theorem superMatrix_smul (c : ℚ) (m : Fin 13 → ℚ) : superMatrix (c • m) = c • superMatrix m := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [superMatrix]

theorem superMatrix_injective : Function.Injective superMatrix := by
  intro m n h
  have h' := fun i j => congrFun (congrFun h i) j
  ext k
  fin_cases k
  · exact h' 0 0
  · exact h' 0 1
  · exact h' 0 2
  · exact h' 0 3
  · exact h' 0 4
  · exact h' 1 1
  · exact h' 1 2
  · exact h' 1 3
  · exact h' 1 4
  · exact h' 2 2
  · exact h' 2 3
  · exact h' 2 4
  · exact h' 3 4

/-- The polynomial of the Vogel parameters, on a supersymmetric tensor. -/
theorem aeval_cubic {t : (Fin 5 → ℚ) ⊗[ℚ] (Fin 5 → ℚ)} {m : Fin 13 → ℚ}
    (h : tensorMatrix t = superMatrix m) (α β γ : ℚ) :
    tensorMatrix (aeval (splitCasimir isMetrized_ospMetric (ospOneTwo ℚ).isCompl
      (ospOneTwo ℚ).bracket (ospOneTwo ℚ).bracket) ((X + C α) * (X + C β) * (X + C γ)) t) =
      superMatrix (superCasimir (superCasimir (superCasimir m)) +
        (α + β + γ) • superCasimir (superCasimir m) +
        (α * β + β * γ + γ * α) • superCasimir m + (α * β * γ) • m) := by
  have h1 := tensorMatrix_splitCasimir h
  have h2 := tensorMatrix_splitCasimir h1
  rw [aeval_mul_mul_apply, map_add, map_add, map_add, map_smul, map_smul, map_smul, h, h1, h2,
    tensorMatrix_splitCasimir h2, superMatrix_add, superMatrix_add, superMatrix_add,
    superMatrix_smul, superMatrix_smul, superMatrix_smul]

/-- The coordinates of a supersymmetric tensor. -/
theorem tensorMatrix_super {i j : ZMod 2} {x y : Fin 5 → ℚ} (hx : x ∈ (ospOneTwo ℚ).part i)
    (hy : y ∈ (ospOneTwo ℚ).part j) :
    tensorMatrix (x ⊗ₜ y + (-1 : ℚ) ^ (i.val * j.val) • y ⊗ₜ x) =
      superMatrix ![2 * (x 0 * y 0), x 0 * y 1 + x 1 * y 0, x 0 * y 2 + x 2 * y 0,
        x 0 * y 3 + x 3 * y 0, x 0 * y 4 + x 4 * y 0, 2 * (x 1 * y 1), x 1 * y 2 + x 2 * y 1,
        x 1 * y 3 + x 3 * y 1, x 1 * y 4 + x 4 * y 1, 2 * (x 2 * y 2), x 2 * y 3 + x 3 * y 2,
        x 2 * y 4 + x 4 * y 2, x 3 * y 4 - x 4 * y 3] := by
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
    simp only [ospOneTwo, mem_ospPart_zero, mem_ospPart_one] at hx hy <;>
    · ext k l
      fin_cases k <;> fin_cases l <;>
        simp [tensorMatrix_tmul, superMatrix, Matrix.vecMulVec_apply, hx, hy, ZMod.val_one] <;> ring

/-- The Killing form is three times the invariant form. -/
theorem supertrace_ospOneTwo (x y : Fin 5 → ℚ) :
    (ospOneTwo ℚ).supertrace ((ospOneTwo ℚ).bracket x * (ospOneTwo ℚ).bracket y) =
      3 * ospMetric x y := by
  have h : (ospOneTwo ℚ).supertrace ((ospOneTwo ℚ).bracket x * (ospOneTwo ℚ).bracket y) =
      Matrix.trace (LinearMap.toMatrix' ((ospOneTwo ℚ).parityOperator *
        ((ospOneTwo ℚ).bracket x * (ospOneTwo ℚ).bracket y))) := by
    rw [← LinearMap.toMatrix_eq_toMatrix', ← LinearMap.trace_eq_matrix_trace]
    rfl
  rw [h, LinearMap.toMatrix'_mul, LinearMap.toMatrix'_mul, toMatrix'_parityOperator,
    toMatrix'_ospOneTwo, toMatrix'_ospOneTwo]
  simp [Matrix.trace, Fin.sum_univ_five, ospMetric_apply]
  ring

end Published2.LieSuper
