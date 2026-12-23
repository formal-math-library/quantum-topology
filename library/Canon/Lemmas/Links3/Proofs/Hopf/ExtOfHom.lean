import Canon.Lemmas.Links3.Proofs.Hopf.ExtTensorHom
import Canon.Lemmas.RingTheory.ExtAlgebra.FiniteGeneration

/-!
# Extensions and internal homs of modules over a Hopf algebra

Tensoring with `M` and evaluation carry the extensions of the trivial module by the internal hom of
`M` and `N` to those of `M` by `N`.  The proofs use this map for a copy of the internal hom, whose
action of the Hopf algebra is written otherwise.  After the identification of the two internal homs
it is the official isomorphism.

## Main result

* `Published3.Links.ExtOfHom.extOfHomClass_eq`: the maps of extensions agree.
-/

universe u

open Bialgebra CategoryTheory Abelian
open Published3.Links.InternalHom (homObjIso)
open scoped ModuleCat

namespace Published3.Links.ExtOfHom

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

/-- **The maps of extensions agree** after the identification of the internal homs. -/
theorem extOfHomClass_eq (M N : ModuleCat.{u} H) (n : ℕ)
    (y : Ext (trivialModule k H) (homObj k M N) n) :
    extOfHomClass M N n y =
      extHomEquiv M N n (y.comp (Ext.mk₀ (homObjIso k M N).hom) (add_zero n)) := by
  rw [extOfHomClass_apply, ExtTensorHom.extUncurry_eq]
  rfl

end Published3.Links.ExtOfHom
