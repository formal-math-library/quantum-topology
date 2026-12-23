/-
The coinvariants of the tensor square of an enveloping algebra.
-/
import Canon.Published.LieBialgebra.FibreFunctor

/-!
# The coinvariants of the tensor square of an enveloping algebra

The class of `u ⊗ v` in the coinvariants of `U(L) ⊗ U(L)` is `S(u) v`, for the antipode `S`.
-/

open TensorProduct

namespace Published.LieBialgebra

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] envelopingLieRingModule envelopingLieModule

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The class of `u ⊗ v` in the coinvariants of `U(L) ⊗ U(L)` is `S(u) v`. -/
theorem coinvariantMap_tmul_eq_mul (u v : UniversalEnvelopingAlgebra R L) :
    coinvariantMap R L _ (u ⊗ₜ v) = HopfAlgebra.antipode R u * v := by
  have h : UniversalEnvelopingAlgebra.lift R
      (LieModule.toEnd R L (UniversalEnvelopingAlgebra R L)) = Algebra.lmul R _ :=
    UniversalEnvelopingAlgebra.hom_ext R (LieHom.ext fun x =>
      (UniversalEnvelopingAlgebra.lift_ι_apply R _ x).trans rfl)
  rw [coinvariantMap, TensorProduct.lift.tmul, LinearMap.comp_apply, AlgHom.toLinearMap_apply, h]
  rfl

/-- The product of `u₁` and the class of `u₂ ⊗ v` is `ε(u) v`. -/
theorem mul_coinvariantMap_comul (u v : UniversalEnvelopingAlgebra R L) :
    LinearMap.mul' R _ ((coinvariantMap R L _).lTensor _
      (TensorProduct.assoc R _ _ _ (Coalgebra.comul (R := R) u ⊗ₜ v))) =
        Coalgebra.counit (R := R) u • v := by
  have h (t : UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) :
      LinearMap.mul' R _ ((coinvariantMap R L _).lTensor _ (TensorProduct.assoc R _ _ _ (t ⊗ₜ v))) =
        LinearMap.mul' R _ ((HopfAlgebra.antipode R).lTensor _ t) * v := by
    induction t with
    | zero => simp
    | add s t hs ht => simp only [add_tmul, map_add, hs, ht, add_mul]
    | tmul a b => simp [coinvariantMap_tmul_eq_mul, mul_assoc]
  rw [h, HopfAlgebra.mul_antipode_lTensor_comul_apply, Algebra.smul_def]

end Published.LieBialgebra
