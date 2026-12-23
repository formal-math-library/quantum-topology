/-
Functionals on a Hopf algebra along a homomorphism.
-/
import Canon.Lemmas.Hopf.DualSubalgebra
import Mathlib.RingTheory.Bialgebra.Hom

open TensorProduct WithConv

/-!
# Functionals along a homomorphism of Hopf algebras

A homomorphism `π : A → B` of Hopf algebras carries functionals on `B` to functionals on `A`.  On
Hopf algebras of functionals this is a homomorphism of Hopf algebras.

## Main results

* `Hopf.DualSubalgebra.pullback`: the map of algebras.
* `Hopf.DualSubalgebra.map_pullback_comul`: it respects the coproducts.
-/

noncomputable section

namespace Hopf.DualSubalgebra

variable {k : Type*} [Field k] {A B : Type*} [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]
  {O : Subalgebra k (WithConv (A →ₗ[k] k))} {O' : Subalgebra k (WithConv (B →ₗ[k] k))}
  (π : A →ₐc[k] B) (h : ∀ f : O', toConv (val O' f ∘ₗ (π : A →ₗ[k] B)) ∈ O)

/-- Functionals on a Hopf algebra as functionals on another one, along a homomorphism. -/
def pullback : O' →ₐ[k] O where
  toFun f := ⟨toConv (val O' f ∘ₗ (π : A →ₗ[k] B)), h f⟩
  map_one' := val_injective O <| LinearMap.ext fun x ↦ CoalgHomClass.counit_comp_apply π x
  map_mul' f g := Subtype.ext (ofConv_injective
    (LinearMap.convMul_comp_coalgHom_distrib f.1 g.1 (π : A →ₗc[k] B)))
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := val_injective O <| LinearMap.ext fun x ↦
    (val_algebraMap (O := O') c (π x)).trans
      ((congrArg (c * ·) (CoalgHomClass.counit_comp_apply π x)).trans (val_algebraMap c x).symm)

/-- The functional of a pullback. -/
theorem val_pullback (f : O') (x : A) : val O (pullback π h f) x = val O' f (π x) :=
  rfl

/-- The pullback respects the coproducts. -/
theorem map_pullback_comul (hO : IsClosed O) (hO' : IsClosed O') (f : O') :
    TensorProduct.map (pullback π h).toLinearMap (pullback π h).toLinearMap (comul O' f) =
      comul O (pullback π h f) := by
  refine (comul_eq hO fun x y ↦ ?_).symm
  rw [val_pullback, map_mul, ← tensor_comul hO']
  induction comul O' f using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add s t hs ht =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hs, ht]

end Hopf.DualSubalgebra
