import Canon.Lemmas.Links3.Proofs.Hopf.InternalHom
import Canon.Published3.Hopf.TensorHomAdjunction

/-!
# The evaluation of linear maps between modules over a Hopf algebra

The linear maps from a module `M` over a Hopf algebra to a module `N` form a module again, and their
evaluation at the elements of `M` is a homomorphism.  The module of the proofs is the official
internal hom, by `Published3.Links.InternalHom.homObjIso`, and their evaluation is that of the
official adjunction between the tensor product with `M` and the internal hom.

## Main result

* `Published3.Links.ModuleEvaluation.evalHom_eq`: the evaluation is the counit of the adjunction.
-/

universe u

open Bialgebra CategoryTheory
open scoped ModuleCat

namespace Published3.Links.ModuleEvaluation

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] (M N : ModuleCat.{u} H)

/-- **The evaluation** of the proofs is the counit of the official adjunction. -/
theorem evalHom_eq : evalHom k M N =
    (tensorRightFunctor k M).map (InternalHom.homObjIso k M N).hom ≫
      (tensorHomAdjunction k M).counit.app N :=
  tensorObj_hom_ext fun _ _ => rfl

end Published3.Links.ModuleEvaluation
