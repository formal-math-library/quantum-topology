/-
The dual of a finite free Hopf algebra: the official version and that of the other part of the library.
-/
import Canon.Hopf.DualHopfAlgebra
import Canon.Other.Proofs.HopfAlgebra.Dual

/-!
# The two versions of the dual Hopf algebra

Both versions of the dual of a Hopf algebra consist of the linear forms with the convolution
product. The identity on linear forms carries the antipode of one to the antipode of the other, and
for a Hopf algebra that is finite and free as a module it is an isomorphism of bialgebras.

## Main results

* `Published2.Links.HopfRep.dualAlgEquiv_antipodeDual`: the two antipodes agree.
* `Published2.Links.HopfRep.dualBialgEquiv`: the two dual Hopf algebras are isomorphic.
-/

noncomputable section

open scoped TensorProduct

namespace Published2.Links.HopfRep

variable (R A : Type*) [CommRing R] [Ring A] [HopfAlgebra R A]

/-- The identity on linear forms, as an isomorphism between the two versions of the dual algebra of
a Hopf algebra. -/
def dualAlgEquiv : Canon.DualHopf R A ≃ₐ[R] Hopf.Dual R A :=
  AlgEquiv.ofLinearEquiv (Canon.DualHopf.toDual.trans (Hopf.Dual.linearEquiv R A).symm) rfl
    fun _ _ => rfl

variable {R A} in
/-- The isomorphism does not change the values of a linear form. -/
@[simp]
theorem dualAlgEquiv_apply (f : Canon.DualHopf R A) (a : A) :
    dualAlgEquiv R A f a = Canon.DualHopf.toDual f a := rfl

variable {R A} in
/-- **The antipodes of the dual agree.** For every Hopf algebra `A` over a commutative ring, the
identity on linear forms carries the antipode `f ↦ f ∘ S` of `Canon.DualHopf R A` to the official
antipode of the dual. -/
theorem dualAlgEquiv_antipodeDual (f : Canon.DualHopf R A) :
    dualAlgEquiv R A (Canon.DualHopf.antipodeDual f) =
      Hopf.Dual.antipode R A (dualAlgEquiv R A f) := rfl

/-- For a Hopf algebra that is finite and free as a module, the identity on linear forms is an
isomorphism of bialgebras between the two versions of the dual Hopf algebra. -/
def dualBialgEquiv [Module.Finite R A] [Module.Free R A] :
    Canon.DualHopf R A ≃ₐc[R] Hopf.Dual R A :=
  BialgEquiv.ofAlgEquiv (dualAlgEquiv R A) rfl <| AlgHom.ext fun f =>
    Hopf.Dual.tensor_ext fun x y => by
      have h (t : Canon.DualHopf R A ⊗[R] Canon.DualHopf R A) :
          Hopf.Dual.dualDistrib R A (Algebra.TensorProduct.map (dualAlgEquiv R A).toAlgHom
            (dualAlgEquiv R A).toAlgHom t) (x ⊗ₜ y) = Canon.DualHopf.pairing t (x ⊗ₜ y) := by
        induction t with
        | zero => simp
        | tmul f g => rfl
        | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
      exact (h _).trans ((Canon.DualHopf.pairing_comul f x y).trans
        (Hopf.Dual.dualDistrib_comul_tmul R A (dualAlgEquiv R A f) x y).symm)

end Published2.Links.HopfRep

end
