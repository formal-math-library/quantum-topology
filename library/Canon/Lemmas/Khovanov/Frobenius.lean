import Canon.Khovanov.Frobenius
import Mathlib.RingTheory.Coalgebra.Basic

/-!
# Laws of Khovanov's Frobenius algebra

Lemmas about `KhovanovB.comul` and `KhovanovB.counit` on the dual numbers `R[ε]`: their values on
`1` and `ε`, coassociativity, the counit laws, cocommutativity, and the resulting Mathlib
`Coalgebra` structure `KhovanovB.coalgebra` (a definition, not an instance).
-/

open scoped TensorProduct DualNumber

namespace KhovanovB

variable {R : Type*} [CommRing R]

/-- The comultiplication on a general dual number, in terms of its two coordinates. -/
theorem comul_apply (a : R[ε]) :
    comul R a = a.fst • ((1 : R[ε]) ⊗ₜ[R] ε + ε ⊗ₜ[R] 1) + a.snd • ((ε : R[ε]) ⊗ₜ[R] ε) :=
  rfl

/-- The comultiplication sends the unit to `1 ⊗ ε + ε ⊗ 1`. -/
@[simp]
theorem comul_one : comul R 1 = (1 : R[ε]) ⊗ₜ[R] ε + ε ⊗ₜ[R] 1 := by
  simp [comul_apply]

/-- The comultiplication sends the generator `ε` to `ε ⊗ ε`. -/
@[simp]
theorem comul_eps : comul R ε = (ε : R[ε]) ⊗ₜ[R] ε := by
  simp [comul_apply]

/-- The trace of a dual number is its `ε`-coordinate. -/
theorem counit_apply (a : R[ε]) : counit R a = a.snd :=
  rfl

/-- The trace vanishes on the unit. -/
@[simp]
theorem counit_one : counit R 1 = 0 := by
  simp [counit_apply]

/-- The trace of the generator `ε` is `1`. -/
@[simp]
theorem counit_eps : counit R ε = 1 := by
  simp [counit_apply]

/-- Two linear maps out of the dual numbers agree as soon as they agree on `1` and on `ε`. -/
theorem dualNumber_linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : R[ε] →ₗ[R] M} (h1 : f 1 = g 1) (hε : f ε = g ε) : f = g := by
  refine TrivSqZeroExt.linearMap_ext (fun r => ?_) (fun r => ?_)
  · have : (TrivSqZeroExt.inl r : R[ε]) = r • (1 : R[ε]) := by
      ext <;> simp
    rw [this, map_smul, map_smul, h1]
  · rw [DualNumber.inr_eq_smul_eps, map_smul, map_smul, hε]

/-- A linear map out of `R[ε] ⊗ R[ε]` is determined by its values on the four tensors of
`1` and `ε`. -/
theorem dualNumber_tensor_linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : R[ε] ⊗[R] R[ε] →ₗ[R] M}
    (h11 : f ((1 : R[ε]) ⊗ₜ[R] (1 : R[ε])) = g ((1 : R[ε]) ⊗ₜ[R] (1 : R[ε])))
    (h1e : f ((1 : R[ε]) ⊗ₜ[R] (ε : R[ε])) = g ((1 : R[ε]) ⊗ₜ[R] (ε : R[ε])))
    (he1 : f ((ε : R[ε]) ⊗ₜ[R] (1 : R[ε])) = g ((ε : R[ε]) ⊗ₜ[R] (1 : R[ε])))
    (hee : f ((ε : R[ε]) ⊗ₜ[R] (ε : R[ε])) = g ((ε : R[ε]) ⊗ₜ[R] (ε : R[ε]))) : f = g := by
  apply TensorProduct.ext
  apply dualNumber_linearMap_ext
  · apply dualNumber_linearMap_ext
    · simpa using h11
    · simpa using h1e
  · apply dualNumber_linearMap_ext
    · simpa using he1
    · simpa using hee

variable (R)

/-- Coassociativity of `KhovanovB.comul`. -/
theorem comul_coassoc :
    (TensorProduct.assoc R R[ε] R[ε] R[ε]).toLinearMap ∘ₗ (comul R).rTensor R[ε] ∘ₗ comul R =
      (comul R).lTensor R[ε] ∘ₗ comul R := by
  apply dualNumber_linearMap_ext
  · simp [TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  · simp

/-- `KhovanovB.counit` is a left counit for `KhovanovB.comul`. -/
theorem counit_rTensor_comul :
    (counit R).rTensor R[ε] ∘ₗ comul R = TensorProduct.mk R R R[ε] 1 := by
  apply dualNumber_linearMap_ext <;> simp

/-- `KhovanovB.counit` is a right counit for `KhovanovB.comul`. -/
theorem counit_lTensor_comul :
    (counit R).lTensor R[ε] ∘ₗ comul R = (TensorProduct.mk R R[ε] R).flip 1 := by
  apply dualNumber_linearMap_ext <;> simp

/-- `KhovanovB.comul` is cocommutative. -/
theorem comm_comp_comul :
    (TensorProduct.comm R R[ε] R[ε]).toLinearMap ∘ₗ comul R = comul R := by
  apply dualNumber_linearMap_ext
  · simp [add_comm]
  · simp

/-- Khovanov's Frobenius algebra as a coalgebra: the `R`-coalgebra structure on `A = R[ε]` with
comultiplication `KhovanovB.comul` and counit `KhovanovB.counit`.  It is a definition, not an
instance; use it with `letI`. -/
@[reducible]
noncomputable def coalgebra : Coalgebra R R[ε] where
  comul := comul R
  counit := counit R
  coassoc := comul_coassoc R
  rTensor_counit_comp_comul := counit_rTensor_comul R
  lTensor_counit_comp_comul := counit_lTensor_comul R

end KhovanovB
