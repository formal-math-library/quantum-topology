/-
The laws of a Hopf algebra for the structure maps of the Drinfeld double of a finite-dimensional
Hopf algebra over a field.
-/
import Canon.Hopf.DrinfeldDoubleAlgebra
import Canon.Lemmas.Hopf.DoubleHopf

/-!
# The Drinfeld double is a Hopf algebra: the laws

Let `H` be a finite-dimensional Hopf algebra over a field `k`. This file proves that the
coproduct `Hopf.DrinfeldDouble.comul`, the counit `Hopf.DrinfeldDouble.counit` and the antipode
`Hopf.DrinfeldDouble.antipode` satisfy the laws of a Hopf algebra on the algebra
`Hopf.DrinfeldDouble k H`. They are the maps `Hopf.doubleComul`, `Hopf.doubleCounit` and
`Hopf.doubleAntipode` of `Canon.Lemmas.Hopf.DoubleHopf`, for the inverse of the antipode of `H`,
and the laws are transported from there.

## Main results

* `Hopf.DrinfeldDouble.comul_coassoc`, `Hopf.DrinfeldDouble.rTensor_counit_comp_comul`,
  `Hopf.DrinfeldDouble.lTensor_counit_comp_comul`: the laws of a coalgebra.
* `Hopf.DrinfeldDouble.counit_one`, `Hopf.DrinfeldDouble.counit_mul`,
  `Hopf.DrinfeldDouble.comul_one`, `Hopf.DrinfeldDouble.comul_mul`: the counit and the coproduct
  are unital and multiplicative.
* `Hopf.DrinfeldDouble.mul_antipode_rTensor_comul`,
  `Hopf.DrinfeldDouble.mul_antipode_lTensor_comul`: the antipode identities.
-/

open TensorProduct

namespace Hopf

namespace DrinfeldDouble

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The antipode of the Drinfeld double is the map `Hopf.doubleAntipode` attached to the
inverse of the antipode of `H`. -/
theorem antipode_eq_doubleAntipode :
    antipode k H = doubleAntipode k (antipodeInv_antipode k H) (antipode_antipodeInv k H) := by
  change TensorProduct.lift (mul k H) ∘ₗ _ = TensorProduct.lift (doubleMul k _ _) ∘ₗ _
  rw [mul_eq_doubleMul]
  rfl

/-- The coproduct of the Drinfeld double is coassociative. -/
theorem comul_coassoc :
    (TensorProduct.assoc k (Carrier k H) (Carrier k H)
        (Carrier k H)).toLinearMap ∘ₗ (comul k H).rTensor (Carrier k H) ∘ₗ
        comul k H =
      (comul k H).lTensor (Carrier k H) ∘ₗ comul k H :=
  doubleComul_coassoc k H

/-- The counit of the Drinfeld double is a left counit for its coproduct. -/
theorem rTensor_counit_comp_comul :
    (counit k H).rTensor (Carrier k H) ∘ₗ comul k H =
      TensorProduct.mk k k (Carrier k H) 1 :=
  rTensor_doubleCounit_comp_doubleComul k H

/-- The counit of the Drinfeld double is a right counit for its coproduct. -/
theorem lTensor_counit_comp_comul :
    (counit k H).lTensor (Carrier k H) ∘ₗ comul k H =
      (TensorProduct.mk k (Carrier k H) k).flip 1 :=
  lTensor_doubleCounit_comp_doubleComul k H

/-- The counit of the Drinfeld double sends the unit to `1`. -/
theorem counit_one : counit k H 1 = 1 :=
  doubleCounit_one_tmul_one k H

/-- The counit of the Drinfeld double is multiplicative. -/
theorem counit_mul (s t : Carrier k H) :
    counit k H (s * t) = counit k H s * counit k H t := by
  change counit k H (mul k H s t) = _
  rw [mul_eq_doubleMul]
  exact doubleCounit_doubleMul (antipodeInv_antipode k H) (antipode_antipodeInv k H) s t

/-- The coproduct of the Drinfeld double sends the unit to the unit. -/
theorem comul_one : comul k H 1 = 1 :=
  doubleComul_one_tmul_one k H

/-- The product of `D(H) ⊗ D(H)` is the componentwise product. -/
theorem tmul_mul_eq_map₂ (W W' : Carrier k H ⊗[k] Carrier k H) :
    W * W' = TensorProduct.map₂ (mul k H) (mul k H) W W' := by
  induction W with
  | zero => simp
  | add W V hW hV => simp only [add_mul, map_add, LinearMap.add_apply, hW, hV]
  | tmul s s' =>
    induction W' with
    | zero => simp
    | add W V hW hV => simp only [mul_add, map_add, hW, hV]
    | tmul t t' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      rfl

/-- The coproduct of the Drinfeld double is multiplicative. -/
theorem comul_mul (s t : Carrier k H) :
    comul k H (s * t) = comul k H s * comul k H t := by
  rw [tmul_mul_eq_map₂]
  change comul k H (mul k H s t) = _
  rw [mul_eq_doubleMul]
  exact doubleComul_doubleMul (antipodeInv_antipode k H) (antipode_antipodeInv k H) s t

/-- The multiplication map of the Drinfeld double. -/
theorem mul'_eq_lift_mul :
    LinearMap.mul' k (Carrier k H) = TensorProduct.lift (mul k H) :=
  rfl

/-- The unit map of the Drinfeld double. -/
theorem linearMap_eq_toSpanSingleton :
    Algebra.linearMap k (Carrier k H) =
      LinearMap.toSpanSingleton k (Carrier k H) (inl k H 1) := by
  ext
  simp [Algebra.algebraMap_eq_smul_one, one_def]

/-- The antipode of the Drinfeld double is a left convolution inverse of the identity:
`∑ S s₁ * s₂ = ε s`. -/
theorem mul_antipode_rTensor_comul :
    LinearMap.mul' k (Carrier k H) ∘ₗ (antipode k H).rTensor (Carrier k H) ∘ₗ
        comul k H =
      Algebra.linearMap k (Carrier k H) ∘ₗ counit k H := by
  rw [mul'_eq_lift_mul, linearMap_eq_toSpanSingleton, antipode_eq_doubleAntipode,
    mul_eq_doubleMul]
  exact lift_doubleMul_rTensor_doubleAntipode_doubleComul (antipodeInv_antipode k H)
    (antipode_antipodeInv k H)

/-- The antipode of the Drinfeld double is a right convolution inverse of the identity:
`∑ s₁ * S s₂ = ε s`. -/
theorem mul_antipode_lTensor_comul :
    LinearMap.mul' k (Carrier k H) ∘ₗ (antipode k H).lTensor (Carrier k H) ∘ₗ
        comul k H =
      Algebra.linearMap k (Carrier k H) ∘ₗ counit k H := by
  rw [mul'_eq_lift_mul, linearMap_eq_toSpanSingleton, antipode_eq_doubleAntipode,
    mul_eq_doubleMul]
  exact lift_doubleMul_lTensor_doubleAntipode_doubleComul (antipodeInv_antipode k H)
    (antipode_antipodeInv k H)

end DrinfeldDouble

end Hopf
