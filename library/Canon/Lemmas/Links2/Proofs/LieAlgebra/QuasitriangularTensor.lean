/-
Symmetric invariant tensors as quasitriangular Lie quasi-bialgebras.
-/
import Canon.CategoryTheory.Monoidal.Braided.Coboundary
import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.EnvelopingPower

/-!
# Quasitriangular Lie quasi-bialgebras

A quasitriangular Lie quasi-bialgebra on a Lie algebra is a symmetric tensor which the adjoint
action kills.  `Canon.FiniteType.IsQuasitriangularTensor` is the condition on a tensor, and the
official `QuasitriangularLieQuasiBialgebra` is the type of the tensors with this condition.

## Main definition

* `Published2.Links.LieAlgebra.quasitriangularTensorEquiv`

## Main result

* `Published2.Links.LieAlgebra.isQuasitriangularTensor_iff`
-/

open Canon.FiniteType
open scoped TensorProduct

namespace Published2.Links.LieAlgebra

variable {k g : Type*} [CommRing k] [LieRing g] [_root_.LieAlgebra k g]

/-- The tensors that satisfy `Canon.FiniteType.IsQuasitriangularTensor` are the official
quasitriangular Lie quasi-bialgebras on the Lie algebra, for every Lie algebra over a commutative
ring. -/
def quasitriangularTensorEquiv :
    {t : g ⊗[k] g // IsQuasitriangularTensor t} ≃ QuasitriangularLieQuasiBialgebra k g where
  toFun t := ⟨t.1, t.2.symm, fun x => t.2.invariant x⟩
  invFun T := ⟨T.t, T.comm_t, fun x => T.t_mem x⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Quasitriangular Lie quasi-bialgebras.**  For every Lie algebra over a commutative ring a
tensor satisfies `Canon.FiniteType.IsQuasitriangularTensor` exactly when it is the tensor of an
official `QuasitriangularLieQuasiBialgebra`. -/
theorem isQuasitriangularTensor_iff (t : g ⊗[k] g) :
    IsQuasitriangularTensor t ↔ ∃ T : QuasitriangularLieQuasiBialgebra k g, T.t = t :=
  ⟨fun h => ⟨quasitriangularTensorEquiv ⟨t, h⟩, rfl⟩,
    fun ⟨T, h⟩ => h ▸ (quasitriangularTensorEquiv.symm T).2⟩

end Published2.Links.LieAlgebra
