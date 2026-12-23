import Mathlib.RingTheory.TensorProduct.Maps
import Canon.Lemmas.Lie.LegPair
import Canon.Lemmas.PiTensorProduct.LiftCommute

/-!
# The tensor square of the adjoint representation of `U(g)`

The enveloping algebra `U(g)` acts on `g` by the adjoint representation, and its tensor square
acts on `g ⊗ g` factor by factor.  This file defines the resulting homomorphism
`UniversalEnvelopingAlgebra.adjointSq` from `U(g)^{⊗ 2}` to the endomorphisms of `g ⊗ g` and
computes it on elements of `g` placed in a factor, on the diagonal copy of `g`, on a two-tensor
placed in the two factors, and after the exchange of the two factors.

## Main definitions

* `UniversalEnvelopingAlgebra.adjoint`: the adjoint representation of `U(g)` on `g`.
* `UniversalEnvelopingAlgebra.adjointSq`: the action of `U(g)^{⊗ 2}` on `g ⊗ g`.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

attribute [local instance] LieRing.ofAssociativeRing

/-- The adjoint representation of `U(g)` on `g`. -/
noncomputable def adjoint : UniversalEnvelopingAlgebra k g →ₐ[k] Module.End k g :=
  lift k (LieAlgebra.ad k g)

/-- The adjoint representation of `U(g)` sends an element of `g` to its adjoint action. -/
@[simp]
theorem adjoint_ι (x : g) : adjoint k g (ι k x) = LieAlgebra.ad k g x :=
  lift_ι_apply k (LieAlgebra.ad k g) x

/-- The two commuting actions of `U(g)` on `g ⊗ g`: through the first and through the second
factor. -/
noncomputable def adjointSqLeg :
    Fin 2 → (UniversalEnvelopingAlgebra k g →ₐ[k] Module.End k (g ⊗[k] g)) :=
  ![(Module.End.rTensorAlgHom k g g).comp (adjoint k g),
    (Module.End.lTensorAlgHom k g g).comp (adjoint k g)]

/-- The actions of `U(g)` on `g ⊗ g` through the first and through the second factor
commute. -/
theorem adjointSqLeg_commute :
    Pairwise fun i j => ∀ a b, Commute (adjointSqLeg k g i a) (adjointSqLeg k g j b) := by
  have key : ∀ a b, Commute (adjointSqLeg k g 0 a) (adjointSqLeg k g 1 b) := fun a b => by
    change LinearMap.rTensor g (adjoint k g a) * LinearMap.lTensor g (adjoint k g b) =
      LinearMap.lTensor g (adjoint k g b) * LinearMap.rTensor g (adjoint k g a)
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor]
  intro i j hij a b
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact key a b
  · exact (key b a).symm
  · exact absurd rfl hij

/-- The action of `U(g) ⊗ U(g)` on `g ⊗ g`: the tensor square of the adjoint representation. -/
noncomputable def adjointSq :
    (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →ₐ[k] Module.End k (g ⊗[k] g) :=
  PiTensorProduct.liftCommute (adjointSqLeg k g) (adjointSqLeg_commute k g)

/-- An element of `g` in the first factor acts on the first factor of `g ⊗ g`. -/
theorem adjointSq_legι_zero (x a b : g) :
    adjointSq k g (legι k g 2 0 x) (a ⊗ₜ[k] b) = ⁅x, a⁆ ⊗ₜ[k] b := by
  rw [legι_apply, adjointSq, PiTensorProduct.liftCommute_single]
  change LinearMap.rTensor g (adjoint k g (ι k x)) (a ⊗ₜ[k] b) = _
  rw [LinearMap.rTensor_tmul, adjoint_ι, LieAlgebra.ad_apply]

/-- An element of `g` in the second factor acts on the second factor of `g ⊗ g`. -/
theorem adjointSq_legι_one (x a b : g) :
    adjointSq k g (legι k g 2 1 x) (a ⊗ₜ[k] b) = a ⊗ₜ[k] ⁅x, b⁆ := by
  rw [legι_apply, adjointSq, PiTensorProduct.liftCommute_single]
  change LinearMap.lTensor g (adjoint k g (ι k x)) (a ⊗ₜ[k] b) = _
  rw [LinearMap.lTensor_tmul, adjoint_ι, LieAlgebra.ad_apply]

/-- The diagonal copy of `g` acts on `g ⊗ g` by the tensor product of the adjoint actions. -/
theorem adjointSq_diag (x a b : g) :
    adjointSq k g (diag k g 2 x) (a ⊗ₜ[k] b) = ⁅x, a⁆ ⊗ₜ[k] b + a ⊗ₜ[k] ⁅x, b⁆ := by
  rw [diag, legSum_apply, Fin.sum_univ_two, map_add, LinearMap.add_apply, adjointSq_legι_zero,
    adjointSq_legι_one]

/-- A two-tensor placed in the two factors acts on `g ⊗ g` factor by factor. -/
theorem adjointSq_legPair_tmul (a b u v : g) :
    adjointSq k g (legPair k g 2 0 1 (a ⊗ₜ[k] b)) (u ⊗ₜ[k] v) = ⁅a, u⁆ ⊗ₜ[k] ⁅b, v⁆ := by
  rw [legPair_tmul, map_mul, Module.End.mul_apply, adjointSq_legι_one, adjointSq_legι_zero]

/-- The exchange of the two factors of `U(g) ⊗ U(g)` corresponds to the exchange of the two
factors of `g ⊗ g`. -/
theorem adjointSq_tensorPowerMap_swap (y : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    adjointSq k g (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) y) =
      (TensorProduct.comm k g g).toLinearMap ∘ₗ adjointSq k g y ∘ₗ
        (TensorProduct.comm k g g).symm.toLinearMap := by
  have h : (adjointSq k g).comp
        (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))) =
      ((TensorProduct.comm k g g).conjAlgEquiv k).toAlgHom.comp (adjointSq k g) := by
    refine PiTensorProduct.algHom_ext fun i => hom_ext _ (LieHom.ext fun x => ?_)
    refine TensorProduct.ext' fun a b => ?_
    change adjointSq k g (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))
        (legι k g 2 i x)) (a ⊗ₜ[k] b) =
      TensorProduct.comm k g g (adjointSq k g (legι k g 2 i x)
        ((TensorProduct.comm k g g).symm (a ⊗ₜ[k] b)))
    rw [tensorPowerMap_apply_legι, TensorProduct.comm_symm_tmul]
    fin_cases i
    · have hf : (Finset.univ.filter fun j : Fin 2 =>
          (![some 1, some 0] : Fin 2 → Option (Fin 2)) j = some 0) = {1} := by decide
      change adjointSq k g (∑ j ∈ Finset.univ.filter fun j : Fin 2 =>
          (![some 1, some 0] : Fin 2 → Option (Fin 2)) j = some 0, legι k g 2 j x) (a ⊗ₜ[k] b) =
        TensorProduct.comm k g g (adjointSq k g (legι k g 2 0 x) (b ⊗ₜ[k] a))
      rw [hf, Finset.sum_singleton, adjointSq_legι_one, adjointSq_legι_zero,
        TensorProduct.comm_tmul]
    · have hf : (Finset.univ.filter fun j : Fin 2 =>
          (![some 1, some 0] : Fin 2 → Option (Fin 2)) j = some 1) = {0} := by decide
      change adjointSq k g (∑ j ∈ Finset.univ.filter fun j : Fin 2 =>
          (![some 1, some 0] : Fin 2 → Option (Fin 2)) j = some 1, legι k g 2 j x) (a ⊗ₜ[k] b) =
        TensorProduct.comm k g g (adjointSq k g (legι k g 2 1 x) (b ⊗ₜ[k] a))
      rw [hf, Finset.sum_singleton, adjointSq_legι_zero, adjointSq_legι_one,
        TensorProduct.comm_tmul]
  exact DFunLike.congr_fun h y

end UniversalEnvelopingAlgebra
