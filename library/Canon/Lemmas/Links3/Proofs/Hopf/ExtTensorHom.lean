import Canon.Lemmas.Links3.Proofs.Hopf.ModuleEvaluation
import Canon.Published3.Hopf.ExtTensorHom

/-!
# Extensions of tensor products of modules over a Hopf algebra

The proofs send a class of `Ext^n(X, Hom(M, N))` to one of `Ext^n(X ⊗ M, N)`: it is tensored with
`M` and composed with the evaluation.  This map is the official isomorphism
`Published3.extTensorHomEquiv`, and so it is bijective.

## Main results

* `Published3.Links.ExtTensorHom.extUncurry_eq`: the map of the proofs is the official isomorphism.
* `Published3.Links.ExtTensorHom.bijective_extUncurry`: it is bijective.
-/

universe u

open Bialgebra CategoryTheory Abelian
open Published3.Links.InternalHom (homObjIso)
open Published3.Links.ModuleEvaluation (evalHom_eq)
open scoped ModuleCat

namespace Published3.Links.ExtTensorHom

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] {X M N : ModuleCat.{u} H} {n : ℕ}

/-- **Classes out of a tensor product.** The class of `Ext^n(X ⊗ M, N)` which the proofs assign to a
class of `Ext^n(X, Hom(M, N))` is the official one. -/
theorem extUncurry_eq (y : Ext X (homObj k M N) n) : extUncurry y =
    extTensorHomEquiv X M N n (y.comp (Ext.mk₀ (homObjIso k M N).hom) (add_zero n)) := by
  change _ = ((y.comp (Ext.mk₀ (homObjIso k M N).hom) (add_zero n)).mapExactFunctor
    (tensorRightFunctor k M)).comp (Ext.mk₀ ((tensorHomAdjunction k M).counit.app N)) (add_zero n)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, ← evalHom_eq, extUncurry]

/-- The map of the proofs on classes is bijective. -/
theorem bijective_extUncurry :
    Function.Bijective (extUncurry (k := k) (X := X) (M := M) (N := N) (n := n)) := by
  refine ⟨fun y z h => ?_, extUncurry_surjective⟩
  have h1 := (extTensorHomEquiv X M N n).injective
    ((extUncurry_eq y).symm.trans (h.trans (extUncurry_eq z)))
  have h2 := congrArg (Ext.comp · (Ext.mk₀ (homObjIso k M N).inv) (add_zero n)) h1
  simpa [Ext.comp_assoc_of_third_deg_zero] using h2

end Published3.Links.ExtTensorHom
