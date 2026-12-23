/-
Agreement of the adjunctions between free equivariant modules and representations.
-/
import Canon.Lemmas.Links3.Proofs.CharacterVariety.FreeEquivariantModule
import Canon.Published3.CharacterStack.FreeEquivariantAdjunction

/-!
# The universal property of free equivariant modules

Let `G = Spec H` be an affine group scheme over a field and `Γ` a group.  A map of representations
from `V` to an equivariant module `M` over the functions on the homomorphisms of `Γ` into `G` gives
a map from the free equivariant module on `V` to `M`, in the proofs and officially.  The two maps
are the same, so the two adjunctions agree.

## Main result

* `Published3.Links.FreeEquivariantAdjunction.homEquiv_symm`: the maps from a free module.
-/

namespace Published3.Links.FreeEquivariantAdjunction

open CategoryTheory TensorProduct FactorizationHomology.Bridge EquivariantModules
open FreeEquivariantModule

universe u

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Γ : Type u} [Group Γ]
  {V : Comod.{u, u, u} k H} {M : EquivariantModule (conjugation k H Γ)}

/-- **The maps from a free equivariant module.**  The map that belongs to a map `f` of
representations is in the proofs the official one. -/
theorem homEquiv_symm (f : V ⟶ (EquivariantModule.forget _).obj M) :
    (equivalence k H Γ).inverse.map (((EquivariantModule.freeAdjunction
        (isAlgebraCoaction_conjugation k H Γ)).homEquiv V M).symm f) =
      (freeObjIso Γ V).hom ≫ ((Canon.EquivariantModule.freeAdjunction k H Γ).homEquiv
        ((comodRepEquivalence k H).functor.obj V) ((equivalence k H Γ).inverse.obj M)).symm
          ((comodRepEquivalence k H).functor.map f) := by
  refine Canon.EquivariantModule.hom_ext (TensorProduct.ext' fun a v => ?_)
  exact LinearMap.liftBaseChange_tmul (A := Canon.HomAlgebra k H Γ)
    (LinearMap.id : M.comod.carrier →ₗ[k] _) a (Comod.Hom.toLinearMap f v)

end Published3.Links.FreeEquivariantAdjunction
