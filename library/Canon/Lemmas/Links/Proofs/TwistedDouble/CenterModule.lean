import Canon.Lemmas.TwistedQuantumDouble.CenterRep
import Canon.Published.TwistedDouble.CenterModule

/-!
# Modules over the twisted quantum double from the centre, in two versions

An object of the Drinfeld centre of `Vec_G^ω` gives a module over the twisted quantum double
`D^ω(G)`, on the column vectors in its basis. The action, the module and the functor from the centre
are defined twice, with equal results.

## Main results

* `Published.Links.CenterModule.centerAction_eq`: the actions are equal.
* `Published.Links.CenterModule.centerRepObj_eq`: the modules are equal.
* `Published.Links.CenterModule.centerRep_eq`: the functors are equal.
-/

universe u

open CategoryTheory TensorCat groupCohomology

namespace Published.Links.CenterModule

open Published.TwistedDouble

variable {k : Type u} [Field k] {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {ω : mulCocycles₃ G kˣ} (hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c)

omit [Fintype G] in
/-- **The action.** For every object `X` of the centre, the action
`TwistedQuantumDouble.centerAction X` of the twisted quantum double is
`Published.TwistedDouble.centerAction X`. -/
theorem centerAction_eq (X : DrinfeldCenter (VecG k ω)) :
    TwistedQuantumDouble.centerAction X = centerAction X :=
  rfl

/-- **The module.** For every object `X` of the centre, the module
`TwistedQuantumDouble.centerRepObj hω X` is `Published.TwistedDouble.centerModule hω X`. -/
theorem centerRepObj_eq (X : DrinfeldCenter (VecG k ω)) :
    TwistedQuantumDouble.centerRepObj hω X = centerModule hω X :=
  rfl

/-- **The functor.** The functor `TwistedQuantumDouble.centerRep hω` from the centre to modules is
`Published.TwistedDouble.centerModuleFunctor hω`. -/
theorem centerRep_eq : TwistedQuantumDouble.centerRep hω = centerModuleFunctor hω :=
  rfl

end Published.Links.CenterModule
