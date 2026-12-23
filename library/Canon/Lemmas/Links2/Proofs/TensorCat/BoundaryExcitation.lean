import Canon.Lemmas.TensorCat.BoundaryStrip.FusionEquivalence
import Canon.Published2.BoundaryExcitation.Functor

/-!
# Boundary excitations of module functors

The proofs give a boundary excitation for every module functor of a module category, and they
describe the morphisms between module functors by natural transformations of hom spaces. These are
the official boundary excitation and the official functor from module functors to boundary
excitations, for all module functors.

## Main results

* `excitation_eq`, `excitationFunctor_eq`: the excitations and the functors agree.
* `homStripEquiv_app`: the descriptions of the morphisms agree.
-/

universe w v u v' u'

open CategoryTheory MonoidalCategory TensorCat

namespace Published2.Links.TensorCat

variable {k : Type w} [Field k] {C : Type u'} [Category.{v'} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [Preadditive C] [Linear k C] [ActionLinear k C M] [IsLocallyFinite k M]

/-- The boundary excitation of a module functor is the official one, for every module functor. -/
theorem excitation_eq (F : ModuleEnd k C M) :
    BoundaryStrip.excitation F = Published2.BoundaryExcitation.ofModuleFunctor k C F.toFunctor :=
  rfl

/-- The functor from the module functors to the boundary excitations is the official one. -/
theorem excitationFunctor_eq :
    BoundaryStrip.excitationFunctor k C M = Published2.BoundaryExcitation.ofModuleEnd k C M :=
  rfl

/-- For every morphism `τ` of module functors, the natural transformation of the proofs and the
official morphism of boundary excitations do the same to every state. -/
theorem homStripEquiv_app (F G : ModuleEnd k C M) (τ : F ⟶ G) {a b : M}
    (e : a ⟶ F.toFunctor.obj b) :
    ((BoundaryStrip.homStripEquiv F G τ).1.app b).app (Opposite.op a) e =
      ((Published2.BoundaryExcitation.ofModuleEnd k C M).map τ.mop).app a b e :=
  rfl

end Published2.Links.TensorCat
