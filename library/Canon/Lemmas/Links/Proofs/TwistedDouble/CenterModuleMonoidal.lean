import Canon.Lemmas.TwistedQuantumDouble.CenterRepBraided
import Canon.Published.TwistedDouble.CenterModuleMonoidal

/-!
# Two monoidal structures of the functor from the centre to modules over the twisted double

The functor `TwistedQuantumDouble.centerRep` from the Drinfeld centre of `Vec_G^ω` to the modules
over the twisted quantum double is `Published.TwistedDouble.centerModuleFunctor`: both send an
object to the functions on its basis. The comparisons of tensor products and of the units are the
same as well.

## Main results

* `Published.Links.CenterModuleMonoidal.centerRepTensorIso_eq`: the comparisons of tensor products.
* `Published.Links.CenterModuleMonoidal.centerRepCoreMonoidal_eq`: the monoidal structures.
-/

universe u

open CategoryTheory TensorCat groupCohomology Published.TwistedDouble

namespace Published.Links.CenterModuleMonoidal

variable {k : Type u} [Field k] {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {ω : mulCocycles₃ G kˣ} (hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c)

/-- **The comparisons of tensor products**: `TwistedQuantumDouble.centerRepTensorIso` is the
isomorphism `Published.TwistedDouble.centerModuleTensorIso`. -/
theorem centerRepTensorIso_eq (X Y : (DrinfeldCenter (VecG k ω))ᵒᵖ) :
    TwistedQuantumDouble.centerRepTensorIso X.unop Y.unop = centerModuleTensorIso hω X Y :=
  rfl

/-- **The monoidal structures**: `TwistedQuantumDouble.centerRepCoreMonoidal`, on the functor
`TwistedQuantumDouble.centerRep`, is `Published.TwistedDouble.centerModuleMonoidal`, on the functor
`Published.TwistedDouble.centerModuleFunctor`, which is the same functor. -/
theorem centerRepCoreMonoidal_eq :
    TwistedQuantumDouble.centerRepCoreMonoidal hω = centerModuleMonoidal hω :=
  rfl

end Published.Links.CenterModuleMonoidal
