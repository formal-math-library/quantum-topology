/-
The algebra map from the Drinfeld double of a finite-dimensional quasitriangular Hopf algebra
onto the Hopf algebra itself, given by the R-matrix.
-/
import Canon.Hopf.DrinfeldDoubleHopfAlgebra
import Canon.Lemmas.Hopf.RMatrix

/-!
# The projection of the Drinfeld double onto a quasitriangular Hopf algebra

Let `H` be a Hopf algebra with a universal R-matrix `R`.

* `Hopf.IsUniversalRMatrix.evalFstHom`: `f ↦ (f ⊗ id) R` is an algebra map from the dual of `H`
  to `H`, by the first hexagon identity.
* `Hopf.IsUniversalRMatrix.doubleHom`: for finite-dimensional `H` over a field, the map
  `f ⊗ h ↦ (f ⊗ id) R * h` is an algebra map from the Drinfeld double of `H` onto `H`, by the
  intertwining property of `R`; it is the identity on `H`.

Hence every module over `H` is a module over the double with the same submodules.
-/

open Coalgebra HopfAlgebra TensorProduct

noncomputable section

namespace Hopf

section Semiring

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

variable (k H) in
/-- The linear map `f ↦ (f ⊗ id) X` from the linear forms on `H` to `H`. -/
def evalFst (X : H ⊗[k] H) : Dual k H →ₗ[k] H where
  toFun f := TensorProduct.lid k H ((Dual.linearEquiv k H f).rTensor H X)
  map_add' f g := by simp [LinearMap.rTensor_add]
  map_smul' c f := by simp [LinearMap.rTensor_smul]

/-- The value of `evalFst` on a pure tensor: `(f ⊗ id) (a ⊗ b) = f a • b`. -/
@[simp]
theorem evalFst_tmul (a b : H) (f : Dual k H) : evalFst k H (a ⊗ₜ[k] b) f = f a • b :=
  rfl

/-- `evalFst` is additive in the tensor. -/
theorem evalFst_add (X Y : H ⊗[k] H) (f : Dual k H) :
    evalFst k H (X + Y) f = evalFst k H X f + evalFst k H Y f := by
  simp [evalFst]

/-- `evalFst` of the zero tensor is zero. -/
@[simp]
theorem evalFst_zero (f : Dual k H) : evalFst k H 0 f = 0 := by
  simp [evalFst]

/-- `evalFst` commutes with finite sums of tensors. -/
theorem evalFst_sum {ι : Type*} (s : Finset ι) (F : ι → H ⊗[k] H) (f : Dual k H) :
    evalFst k H (∑ i ∈ s, F i) f = ∑ i ∈ s, evalFst k H (F i) f := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi hs => rw [Finset.sum_cons, Finset.sum_cons, evalFst_add, hs]

/-- `(f ⊗ id) ((c ⊗ 1) X (a ⊗ b)) = (f (c · a) ⊗ id) X * b`. -/
theorem evalFst_mul_mul (c a b : H) (f : Dual k H) (X : H ⊗[k] H) :
    evalFst k H ((c ⊗ₜ[k] 1) * (X * (a ⊗ₜ[k] b))) f =
      evalFst k H X (translate k c a f) * b := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [mul_assoc]
  | add X Y hX hY => simp only [add_mul, mul_add, evalFst_add, hX, hY]

/-- `(f ⊗ id) ((1 ⊗ h) X) = h * (f ⊗ id) X`. -/
theorem evalFst_one_tmul_mul (h : H) (f : Dual k H) (X : H ⊗[k] H) :
    evalFst k H ((1 ⊗ₜ[k] h) * X) f = h * evalFst k H X f := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp
  | add X Y hX hY => simp only [mul_add, evalFst_add, hX, hY]

/-- Evaluating two forms at the first two legs of `X₁₃ Y₂₃` gives the product of the values. -/
theorem lid_map_dualDistrib_leg13_mul_leg23 (f g : Dual k H) (X Y : H ⊗[k] H) :
    TensorProduct.lid k H ((Dual.dualDistrib k H (f ⊗ₜ[k] g)).rTensor H
        (leg13 k X * leg23 k Y)) =
      evalFst k H X f * evalFst k H Y g := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X X' hX hX' =>
    simp only [map_add, add_mul, evalFst_add, hX, hX']
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add Y Y' hY hY' => simp only [map_add, mul_add, evalFst_add, hY, hY']
    | tmul c d => simp [leg13, leg23, smul_smul, mul_comm (g c)]

variable {R : H ⊗[k] H}

/-- For a universal R-matrix `R`, the map `f ↦ (f ⊗ id) R` turns the convolution product of
forms into the product of `H`. -/
theorem IsUniversalRMatrix.evalFst_mul (hR : IsUniversalRMatrix k R) (f g : Dual k H) :
    evalFst k H R (f * g) = evalFst k H R f * evalFst k H R g := by
  rw [← lid_map_dualDistrib_leg13_mul_leg23, ← hR.comul_fst, ← LinearMap.comp_apply,
    ← LinearMap.rTensor_comp]
  have h : Dual.linearEquiv k H (f * g) =
      Dual.dualDistrib k H (f ⊗ₜ[k] g) ∘ₗ comul (R := k) (A := H) :=
    LinearMap.ext fun x => Dual.mul_apply_eq_dualDistrib f g x
  rw [← h]
  rfl

/-- For a universal R-matrix `R`, the map `f ↦ (f ⊗ id) R` sends the counit to `1`. -/
theorem IsUniversalRMatrix.evalFst_one (hR : IsUniversalRMatrix k R) :
    evalFst k H R 1 = 1 := by
  have h : Dual.linearEquiv k H (1 : Dual k H) = counit :=
    LinearMap.ext fun x => Dual.one_apply x
  change TensorProduct.lid k H ((Dual.linearEquiv k H (1 : Dual k H)).rTensor H R) = 1
  rw [h]
  exact hR.lid_counit_rTensor

/-- The algebra map `f ↦ (f ⊗ id) R` from the dual of `H` to `H`, for a universal R-matrix
`R`. -/
def IsUniversalRMatrix.evalFstHom (hR : IsUniversalRMatrix k R) : Dual k H →ₐ[k] H :=
  AlgHom.ofLinearMap (evalFst k H R) hR.evalFst_one hR.evalFst_mul

/-- The algebra map `f ↦ (f ⊗ id) R`, evaluated. -/
@[simp]
theorem IsUniversalRMatrix.evalFstHom_apply (hR : IsUniversalRMatrix k R) (f : Dual k H) :
    hR.evalFstHom f = evalFst k H R f :=
  rfl

variable (k) in
/-- The linear map `a ⊗ (b ⊗ c) ↦ (T c ⊗ 1) X (a ⊗ b)`, for a linear map `X` on `H ⊗ H`. -/
private def sandwich (T : H →ₗ[k] H) (X : H ⊗[k] H →ₗ[k] H ⊗[k] H) :
    H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
  LinearMap.mul' k (H ⊗[k] H) ∘ₗ
    TensorProduct.map ((TensorProduct.mk k H H).flip 1 ∘ₗ T) X ∘ₗ
    (TensorProduct.comm k (H ⊗[k] H) H).toLinearMap ∘ₗ
    (TensorProduct.assoc k H H H).symm.toLinearMap

/-- On simple tensors the sandwich applies `T` to the last factor and `X` to the first two. -/
private theorem sandwich_tmul (T : H →ₗ[k] H) (X : H ⊗[k] H →ₗ[k] H ⊗[k] H) (a b c : H) :
    sandwich k T X (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = (T c ⊗ₜ[k] 1) * X (a ⊗ₜ[k] b) :=
  rfl

/-- `∑ (T h₃ ⊗ 1) R (h₁ ⊗ h₂) = (1 ⊗ h) R`, for an inverse `T` of the antipode. -/
theorem IsUniversalRMatrix.sum_antipodeInv_mul_mul (hR : IsUniversalRMatrix k R)
    {T : H →ₗ[k] H} (hT : ∀ x, T (antipode k x) = x) (hT' : ∀ x, antipode k (T x) = x) (h : H) :
    ∑ i ∈ (ℛ k h).index, ∑ j ∈ (ℛ k ((ℛ k h).right i)).index,
      (T ((ℛ k ((ℛ k h).right i)).right j) ⊗ₜ[k] 1) *
        (R * ((ℛ k h).left i ⊗ₜ[k] (ℛ k ((ℛ k h).right i)).left j)) =
      (1 ⊗ₜ[k] h) * R := by
  set r := ℛ k h with hr
  set r₁ := fun i => ℛ k (r.left i) with hr₁
  set r₂ := fun i => ℛ k (r.right i) with hr₂
  have hassoc := sum_tmul_tmul_eq r r₁ r₂
  have e1 := congrArg (sandwich k T (LinearMap.mulLeft k R)) hassoc
  have e2 := congrArg (sandwich k T (TensorProduct.comm k H H).toLinearMap) hassoc
  simp only [map_sum, sandwich_tmul, LinearMap.mulLeft_apply] at e1 e2
  refine e1.symm.trans ?_
  have h1 : ∀ i, ∑ j ∈ (r₁ i).index,
      (T (r.right i) ⊗ₜ[k] 1) * (R * ((r₁ i).left j ⊗ₜ[k] (r₁ i).right j)) =
      (∑ j ∈ (r₁ i).index, (T (r.right i) ⊗ₜ[k] 1) *
        (TensorProduct.comm k H H).toLinearMap ((r₁ i).left j ⊗ₜ[k] (r₁ i).right j)) * R := by
    intro i
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← map_sum, (r₁ i).eq,
      hR.mul_comul, LinearEquiv.coe_coe, mul_assoc]
  simp only [h1]
  rw [← Finset.sum_mul, e2]
  congr 1
  have h2 : ∀ i, ∑ j ∈ (r₂ i).index,
      (T ((r₂ i).right j) ⊗ₜ[k] 1) *
        (TensorProduct.comm k H H).toLinearMap (r.left i ⊗ₜ[k] (r₂ i).left j) =
      (1 : H) ⊗ₜ[k] (counit (R := k) (r.right i) • r.left i) := by
    intro i
    simp only [LinearEquiv.coe_coe, TensorProduct.comm_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, ← sum_tmul]
    rw [sum_antipodeInv_mul hT hT' _ _ _ (r₂ i).eq, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
  simp only [h2, ← tmul_sum]
  have h3 := congrArg (TensorProduct.rid k H) (lTensor_counit_comul (R := k) h)
  rw [← r.eq] at h3
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, one_smul] at h3
  rw [h3]

end Semiring

section Double

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {R : H ⊗[k] H}

open DrinfeldDouble in
/-- `f ⊗ h ↦ (f ⊗ id) R * h` respects the commutation relation of the Drinfeld double. -/
theorem IsUniversalRMatrix.doubleLift_one_tmul (hR : IsUniversalRMatrix k R) (h : H)
    (f : Dual k H) :
    doubleLift hR.evalFstHom (AlgHom.id k H)
        (doubleMul k (antipodeInv_antipode k H) (antipode_antipodeInv k H)
          (1 ⊗ₜ[k] h) (f ⊗ₜ[k] 1)) =
      h * evalFst k H R f := by
  rw [doubleMul_one_tmul, doubleRight_apply, ← evalFst_one_tmul_mul,
    ← hR.sum_antipodeInv_mul_mul (antipodeInv_antipode k H) (antipode_antipodeInv k H) h]
  have hc : comulOuter k H h = ∑ i ∈ (ℛ k h).index, ∑ j ∈ (ℛ k ((ℛ k h).right i)).index,
      (((ℛ k h).left i ⊗ₜ[k] (ℛ k ((ℛ k h).right i)).right j) ⊗ₜ[k]
        (ℛ k ((ℛ k h).right i)).left j) := by
    simp only [comulOuter, AlgHom.coe_comp, Function.comp_apply, Bialgebra.comulAlgHom_apply]
    rw [← (ℛ k h).eq]
    simp only [map_sum, Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply,
      AlgHom.id_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (ℛ k ((ℛ k h).right i)).eq]
    simp [tmul_sum]
  rw [hc]
  simp only [evalFst_sum, evalFst_mul_mul]
  simp [biTranslate_tmul]

/-- The algebra map `f ⊗ h ↦ (f ⊗ id) R * h` from the Drinfeld double of a finite-dimensional
Hopf algebra `H` to `H`, for a universal R-matrix `R` of `H`. -/
def IsUniversalRMatrix.doubleHom (hR : IsUniversalRMatrix k R) :
    DrinfeldDouble k H →ₐ[k] H :=
  AlgHom.ofLinearMap (doubleLift hR.evalFstHom (AlgHom.id k H))
    (by
      change doubleLift hR.evalFstHom (AlgHom.id k H) ((1 : Dual k H) ⊗ₜ[k] (1 : H)) = 1
      simp [hR.evalFst_one])
    fun s t => by
      rw [DrinfeldDouble.mul_def, DrinfeldDouble.mul_eq_doubleMul]
      exact doubleLift_doubleMul _ _ _ _ hR.doubleLift_one_tmul s t

/-- The projection of the Drinfeld double onto `H` is the identity on `H`. -/
@[simp]
theorem IsUniversalRMatrix.doubleHom_inr (hR : IsUniversalRMatrix k R) (h : H) :
    hR.doubleHom (DrinfeldDouble.inr k H h) = h := by
  change doubleLift hR.evalFstHom (AlgHom.id k H) ((1 : Dual k H) ⊗ₜ[k] h) = h
  simp [hR.evalFst_one]

/-- The projection of the Drinfeld double onto a quasitriangular Hopf algebra is surjective. -/
theorem IsUniversalRMatrix.doubleHom_surjective (hR : IsUniversalRMatrix k R) :
    Function.Surjective hR.doubleHom :=
  fun h => ⟨DrinfeldDouble.inr k H h, hR.doubleHom_inr h⟩

end Double

end Hopf
