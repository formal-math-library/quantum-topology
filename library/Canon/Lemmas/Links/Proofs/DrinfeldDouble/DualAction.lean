import Canon.Lemmas.Hopf.DoubleCenter.RightCenter
import Canon.Published.DrinfeldDouble.DualAction

/-!
# The action of the linear forms given by a half-braiding

A half-braiding on a representation `V` of a finite-dimensional Hopf algebra `H` makes the linear
forms on `H` act on `V`. `Hopf.DoubleCenter.formHom` takes a half-braiding `V ⊗ X ≅ X ⊗ V` and reads
its inverse at the regular representation in coordinates, `Published.DrinfeldDouble.dualAction`
takes `X ⊗ V ≅ V ⊗ X` and reads it at the regular representation itself. The actions are the same.

## Main results

* `Published.Links.DualAction.formHom_eq`: the two actions are equal.
* `Published.Links.DualAction.formLin_eq`: the same for the underlying linear map.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalOpposite TensorProduct
open Hopf (FDRep)
open Hopf.DoubleCenter (formHom formLin contract)
open Hopf.FDRep (regCoord regCoordEquiv isRepHom_regCoordEquiv)
open Published.DrinfeldDouble (dualAction braidMap regularRep braidMap_naturality)

noncomputable section

namespace Published.Links.DualAction

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

variable (k H) in
/-- The coordinates on `H`, as a morphism from the regular representation. -/
def coordHom : regularRep k H ⟶ regCoord k H :=
  ⟨(regCoordEquiv k H).toLinearMap, isRepHom_regCoordEquiv k H⟩

/-- **The actions of the linear forms given by a half-braiding agree**: `Hopf.DoubleCenter.formHom`
at an object `Z` of the centre is `Published.DrinfeldDouble.dualAction` at the inverse of its
half-braiding. -/
theorem formHom_eq (Z : Center (FDRep k H)) : formHom Z = dualAction Z.2.toRight := by
  refine AlgHom.ext fun f => LinearMap.ext fun v => ?_
  change contract Z f (braidMap Z.2.toRight (regCoord k H) ((coordHom k H).1 (1 : H) ⊗ₜ v)) =
    TensorProduct.rid k Z.1.V ((Hopf.Dual.linearEquiv k H f).lTensor Z.1.V
      (braidMap Z.2.toRight (regularRep k H) ((1 : H) ⊗ₜ v)))
  rw [braidMap_naturality]
  generalize braidMap Z.2.toRight (regularRep k H) ((1 : H) ⊗ₜ v) = t
  induction t with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul w a => simp [contract, coordHom]

/-- The linear map `Hopf.DoubleCenter.formLin` is that of `Published.DrinfeldDouble.dualAction` at
the inverse of the half-braiding. -/
theorem formLin_eq (Z : Center (FDRep k H)) :
    formLin Z = (dualAction Z.2.toRight).toLinearMap :=
  congrArg AlgHom.toLinearMap (formHom_eq Z)

end Published.Links.DualAction
