/-
Kuperberg's rule with twisted integrals for the tensor product of two Hopf algebras.
-/
import Canon.Kuperberg.FramedInvariant
import Canon.Lemmas.Kuperberg.Phase
import Canon.Lemmas.Kuperberg.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# The framed contraction of a tensor product of Hopf algebras

Let `P` and `Q` be normalised pairs of right integrals of finite-dimensional Hopf algebras `A`
and `B` over a field. The tensor products of their integrals and co-integrals form a pair for
`A ⊗ B`. Its phase elements, twisted integrals, twisted co-integrals, tilt and crossing maps
are the tensor products of those of `P` and `Q`, so every contraction of Kuperberg's rule is
the product of the contractions for `A` and for `B`.

## Main results

* `Kuperberg.IntegralPair.tensor`: the pair of the tensor product.
* `Kuperberg.framedContraction_tensor`: the framed contraction is multiplicative.
-/

open WithConv TensorProduct Module Coalgebra HopfAlgebra

namespace Hopf

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Semiring B] [HopfAlgebra k A]
  [HopfAlgebra k B]

/-- The tensor product of two linear forms applied to the first halves of a tensor of `A ⊗ A`
and a tensor of `B ⊗ B`, after the exchange of the middle factors. -/
theorem lid_rTensor_dualDistrib_tensorTensorTensorComm (μA : A →ₗ[k] k) (μB : B →ₗ[k] k)
    (s : A ⊗[k] A) (t : B ⊗[k] B) :
    TensorProduct.lid k (A ⊗[k] B) ((dualDistrib k A B (μA ⊗ₜ μB)).rTensor (A ⊗[k] B)
        (AlgebraTensorModule.tensorTensorTensorComm k k k k A A B B (s ⊗ₜ t))) =
      TensorProduct.lid k A (μA.rTensor A s) ⊗ₜ TensorProduct.lid k B (μB.rTensor B t) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a₁ a₂ =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b₁ b₂ => simp [smul_tmul', smul_smul, mul_comm]
    | add t t' h h' => simp only [tmul_add, map_add, h, h']
  | add s s' h h' => simp only [add_tmul, map_add, h, h']

/-- The tensor product of two right integrals is a right integral in the tensor product. -/
theorem IsRightIntegral.tmul {eA : A} {eB : B} (hA : IsRightIntegral k eA)
    (hB : IsRightIntegral k eB) : IsRightIntegral k (eA ⊗ₜ[k] eB) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, hA a, hB b, TensorProduct.counit_tmul,
      smul_tmul_smul, smul_eq_mul, mul_comm]
  | add x y hx hy => simp only [mul_add, map_add, add_smul, hx, hy]

/-- The tensor product of two right integrals on Hopf algebras is a right integral on the
tensor product. -/
theorem IsRightIntegralOn.dualDistrib {μA : A →ₗ[k] k} {μB : B →ₗ[k] k}
    (hA : IsRightIntegralOn k μA) (hB : IsRightIntegralOn k μB) :
    IsRightIntegralOn k (TensorProduct.dualDistrib k A B (μA ⊗ₜ μB)) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.comul_tmul, lid_rTensor_dualDistrib_tensorTensorTensorComm, hA a, hB b,
      dualDistrib_apply, Algebra.TensorProduct.one_def, smul_tmul_smul]
  | add x y hx hy => simp only [map_add, add_smul, hx, hy]

end Hopf

namespace Kuperberg

variable {k A B : Type*} [Field k] [Ring A] [Ring B] [HopfAlgebra k A] [HopfAlgebra k B]

/-- The normalised pair of the tensor product of two Hopf algebras: the tensor product of the
integrals and the tensor product of the co-integrals. -/
noncomputable def IntegralPair.tensor (P : IntegralPair k A) (Q : IntegralPair k B) :
    IntegralPair k (A ⊗[k] B) :=
  IntegralPair.mk (dualDistrib k A B (P.integral ⊗ₜ Q.integral))
    (P.cointegral ⊗ₜ Q.cointegral)
    (P.isRightIntegralOn.dualDistrib Q.isRightIntegralOn)
    (P.isRightIntegral.tmul Q.isRightIntegral)
    (by rw [dualDistrib_apply, P.integral_cointegral, Q.integral_cointegral, one_mul])

variable (P : IntegralPair k A) (Q : IntegralPair k B)

/-- The phase element of the tensor product is the tensor product of the phase elements. -/
theorem phaseElement_tensor :
    phaseElement (P.tensor Q) = phaseElement P ⊗ₜ phaseElement Q := by
  show TensorProduct.rid k _ ((dualDistrib k A B (P.integral ⊗ₜ Q.integral)).lTensor _
    (comul (P.cointegral ⊗ₜ[k] Q.cointegral))) = _
  rw [TensorProduct.comul_tmul, Hopf.rid_lTensor_dualDistrib_tensorTensorTensorComm]
  rfl

/-- The dual phase element of the tensor product is the tensor product of the dual phase
elements. -/
theorem dualPhase_tensor :
    dualPhase (P.tensor Q) = dualDistrib k A B (dualPhase P ⊗ₜ dualPhase Q) := by
  refine TensorProduct.ext' fun a b => ?_
  show dualDistrib k A B (P.integral ⊗ₜ Q.integral)
    (a ⊗ₜ b * (P.cointegral ⊗ₜ Q.cointegral)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, dualDistrib_apply, dualDistrib_apply]
  rfl

/-- The antipode of the tensor product acts factor by factor. -/
theorem antipode_tensor_apply (a : A) (b : B) :
    antipode k (a ⊗ₜ[k] b) = antipode k a ⊗ₜ antipode k b := by
  simp

/-- The powers of the phase element of the tensor product are the tensor products of the
powers. -/
theorem phaseElementPow_tensor (m : ℤ) :
    phaseElementPow (P.tensor Q) m = phaseElementPow P m ⊗ₜ phaseElementPow Q m := by
  unfold phaseElementPow
  split_ifs
  · rw [phaseElement_tensor, Algebra.TensorProduct.tmul_pow]
  · rw [phaseElement_tensor, antipode_tensor_apply, Algebra.TensorProduct.tmul_pow]

/-- The convolution powers of a tensor product of linear forms are the tensor products of the
powers. -/
theorem toConv_dualDistrib_pow (f : A →ₗ[k] k) (g : B →ₗ[k] k) (n : ℕ) :
    toConv (dualDistrib k A B (f ⊗ₜ g)) ^ n =
      toConv (dualDistrib k A B ((toConv f ^ n).ofConv ⊗ₜ (toConv g ^ n).ofConv)) := by
  induction n with
  | zero => simp only [pow_zero, dualDistrib_conv_one]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, pow_succ]
    exact dualDistrib_convMul _ (toConv f) _ (toConv g)

/-- A tensor product of linear forms after the antipode is the tensor product of the forms
after the antipodes. -/
theorem dualDistrib_comp_antipode (f : A →ₗ[k] k) (g : B →ₗ[k] k) :
    dualDistrib k A B (f ⊗ₜ g) ∘ₗ antipode k =
      dualDistrib k A B ((f ∘ₗ antipode k) ⊗ₜ (g ∘ₗ antipode k)) :=
  TensorProduct.ext' fun a b => by simp

/-- The powers of the dual phase element of the tensor product are the tensor products of the
powers. -/
theorem dualPhasePow_tensor (m : ℤ) :
    dualPhasePow (P.tensor Q) m =
      dualDistrib k A B (dualPhasePow P m ⊗ₜ dualPhasePow Q m) := by
  unfold dualPhasePow
  split_ifs
  · rw [dualPhase_tensor, toConv_dualDistrib_pow, ofConv_toConv]
  · rw [dualPhase_tensor, dualDistrib_comp_antipode, toConv_dualDistrib_pow, ofConv_toConv]

/-- The twisted integrals of the tensor product are the tensor products of the twisted
integrals. -/
theorem twistedIntegral_tensor (m : ℤ) :
    twistedIntegral (P.tensor Q) m =
      dualDistrib k A B (twistedIntegral P m ⊗ₜ twistedIntegral Q m) := by
  refine TensorProduct.ext' fun a b => ?_
  show dualDistrib k A B (P.integral ⊗ₜ Q.integral)
    (a ⊗ₜ b * phaseElementPow (P.tensor Q) m) = _
  rw [phaseElementPow_tensor, Algebra.TensorProduct.tmul_mul_tmul, dualDistrib_apply,
    dualDistrib_apply]
  rfl

/-- The twisted co-integrals of the tensor product are the tensor products of the twisted
co-integrals. -/
theorem twistedCointegral_tensor (m : ℤ) :
    twistedCointegral (P.tensor Q) m = twistedCointegral P m ⊗ₜ twistedCointegral Q m := by
  show TensorProduct.rid k _ ((dualPhasePow (P.tensor Q) m).lTensor _
    (comul (P.cointegral ⊗ₜ[k] Q.cointegral))) = _
  rw [dualPhasePow_tensor, TensorProduct.comul_tmul,
    Hopf.rid_lTensor_dualDistrib_tensorTensorTensorComm]
  rfl

/-- The coadjoint maps of tensor products of linear forms act factor by factor. -/
theorem coadjoint_dualDistrib (f f' : A →ₗ[k] k) (g g' : B →ₗ[k] k) :
    coadjoint (dualDistrib k A B (f ⊗ₜ g)) (dualDistrib k A B (f' ⊗ₜ g')) =
      TensorProduct.map (coadjoint f f') (coadjoint g g') := by
  refine TensorProduct.ext' fun a b => ?_
  simp only [coadjoint, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    TensorProduct.comul_tmul]
  rw [Hopf.rid_lTensor_dualDistrib_tensorTensorTensorComm, TensorProduct.comul_tmul,
    Hopf.lid_rTensor_dualDistrib_tensorTensorTensorComm]

variable [Module.Finite k A] [Module.Finite k B]

/-- The antipode of the tensor product as an automorphism is the tensor product of the
antipodes. -/
theorem antipodeEquiv_tensor :
    antipodeEquiv k (A ⊗[k] B) = TensorProduct.congr (antipodeEquiv k A) (antipodeEquiv k B) :=
  LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun a b => antipode_tensor_apply a b)

/-- The tilt of the tensor product is the tensor product of the tilts. -/
theorem tilt_tensor : tilt (P.tensor Q) = TensorProduct.map (tilt P) (tilt Q) := by
  refine TensorProduct.ext' fun a b => ?_
  simp only [tilt, dualPhase_tensor, dualDistrib_comp_antipode, coadjoint_dualDistrib,
    LinearMap.comp_apply, TensorProduct.map_tmul, antipodeEquiv_tensor, ← zpow_neg_one,
    TensorProduct.congr_zpow, LinearEquiv.mul_eq_trans, LinearEquiv.coe_coe,
    LinearEquiv.trans_apply, TensorProduct.congr_tmul]

omit [Module.Finite k A] [Module.Finite k B] in
/-- The inverse of the tilt of the tensor product is the tensor product of the inverses. -/
theorem tiltInv_tensor : tiltInv (P.tensor Q) = TensorProduct.map (tiltInv P) (tiltInv Q) := by
  refine TensorProduct.ext' fun a b => ?_
  simp only [tiltInv, dualPhase_tensor, dualDistrib_comp_antipode, coadjoint_dualDistrib,
    LinearMap.comp_apply, TensorProduct.map_tmul, antipode_tensor_apply]

/-- The powers of the tilt of the tensor product are the tensor products of the powers. -/
theorem tiltPow_tensor (t : ℤ) :
    tiltPow (P.tensor Q) t = TensorProduct.map (tiltPow P t) (tiltPow Q t) := by
  unfold tiltPow
  split_ifs
  · rw [tilt_tensor, TensorProduct.map_pow]
  · rw [tiltInv_tensor, TensorProduct.map_pow]

/-- The map of a crossing for the tensor product is the tensor product of the maps. -/
theorem crossingMap_tensor (n t : ℤ) :
    crossingMap (P.tensor Q) n t =
      TensorProduct.map (crossingMap P n t) (crossingMap Q n t) := by
  refine TensorProduct.ext' fun a b => ?_
  simp only [crossingMap, LinearMap.comp_apply, TensorProduct.map_tmul, tiltPow_tensor,
    antipodeEquiv_tensor, TensorProduct.congr_zpow, LinearEquiv.coe_coe,
    TensorProduct.congr_tmul]

/-- **Tensor products of Hopf algebras.** The framed contraction of a code for the tensor
product of two Hopf algebras is the product of its contractions for the two. -/
theorem framedContraction_tensor {ι κ X : Type*} [Fintype ι] [Fintype κ] [Fintype X]
    [DecidableEq X] (bA : Basis ι k A) (bB : Basis κ k B) (lower upper : List (ℤ × List X))
    (n t : X → ℤ) :
    framedContraction (bA.tensorProduct bB) (P.tensor Q) lower upper n t =
      framedContraction bA P lower upper n t * framedContraction bB Q lower upper n t := by
  unfold framedContraction contraction
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ,
    ← (Equiv.arrowProdEquivProdArrow X (fun _ => ι) (fun _ => κ)).sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [circleWeight, List.map_map, Function.comp_def, Equiv.arrowProdEquivProdArrow_apply]
  rw [mul_mul_mul_comm, ← List.prod_map_mul, ← List.prod_map_mul]
  congr 2
  · refine List.map_congr_left fun c _ => ?_
    simp only [coord_tensorProduct]
    rw [prod_map_dualDistrib (fun x => toConv (bA.coord (a x).1))
      (fun x => toConv (bB.coord (a x).2)), twistedCointegral_tensor]
    exact dualDistrib_apply _ _ _ _
  · refine List.map_congr_left fun c _ => ?_
    simp only [Basis.tensorProduct_apply', crossingMap_tensor, TensorProduct.map_tmul,
      prod_map_tmul, twistedIntegral_tensor, dualDistrib_apply]

end Kuperberg
