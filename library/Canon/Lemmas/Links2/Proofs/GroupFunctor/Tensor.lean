/-
Tensor products of the representations of a group functor in the proofs and officially.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Representations.Factors
import Canon.Lemmas.Links2.Proofs.GroupFunctor.Rep
import Canon.Published2.GroupFunctor.Restrict

/-!
# Tensor products of representations of a group functor

The functor `toRep` from the representations of the proofs to the official ones keeps tensor
products, of representations and of morphisms, and takes the associativity, unit and symmetry
isomorphisms of the proofs to those of the official symmetric monoidal category.  It also keeps the
external tensor products of representations of two group functors.

## Main results

* `Published2.Links.GroupFunctor.toRep_tensorFunctor`: the tensor products agree.
* `Published2.Links.GroupFunctor.toRep_tensorAssoc`, `toRep_tensorLeftUnit`, `toRep_tensorComm`: so
  do their associativity, unit and symmetry isomorphisms.
* `Published2.Links.GroupFunctor.toRep_externalProduct`: the external tensor products agree.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct Canon

noncomputable section

namespace Published2.Links.GroupFunctor

open Published2.GroupFunctor

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (V W U : AlgebraicRep G)

/-- **Isomorphisms.** A linear equivalence that commutes with the actions gives the same isomorphism
of representations in the proofs (`Canon.AlgebraicRep.isoMk`) and officially. -/
theorem toRep_isoMk {V W : AlgebraicRep G} (e : V.module ≃ₗ[k] W.module)
    (h : ∀ (R : CommAlgCat.{u} k) (g : G.obj R) (x : R ⊗[k] V.module),
      e.toLinearMap.lTensor R (V.action R g x) = W.action R g (e.toLinearMap.lTensor R x)) :
    (toRep G).mapIso (AlgebraicRep.isoMk e h) =
      Rep.isoOfLinearEquiv (V := (toRep G).obj V) (W := (toRep G).obj W) e
        fun R g => LinearMap.ext fun x => (h R g x).symm := rfl

/-- **Tensor products of representations.** The representation `Canon.AlgebraicRep.tensor V W` of
the proofs is the official tensor product. -/
theorem toRep_tensor : (toRep G).obj (AlgebraicRep.tensor V W) =
    Rep.tensorObj ((toRep G).obj V) ((toRep G).obj W) := rfl

/-- **Tensor products of morphisms.** The morphism `Canon.AlgebraicRep.tensorMap f g` of the proofs
is the tensor product in the official monoidal category. -/
theorem toRep_tensorMap {V V' W W' : AlgebraicRep G} (f : V ⟶ V') (g : W ⟶ W') :
    (toRep G).map (AlgebraicRep.tensorMap f g) = (toRep G).map f ⊗ₘ (toRep G).map g := rfl

/-- The trivial representation on the ring is the official unit. -/
theorem toRep_trivial : (toRep G).obj (AlgebraicRep.trivial G (ModuleCat.of k k)) = 𝟙_ (Rep G) :=
  rfl

/-- **Tensor products as a functor.** The functor `Canon.AlgebraicRep.tensorFunctor` of the proofs
is the tensor product of the official monoidal category. -/
theorem toRep_tensorFunctor :
    AlgebraicRep.tensorFunctor G ⋙ (Functor.whiskeringRight _ _ _).obj (toRep G) =
      toRep G ⋙ curriedTensor (Rep G) ⋙ (Functor.whiskeringLeft _ _ _).obj (toRep G) := rfl

/-- **Associativity.** The isomorphism `Canon.AlgebraicRep.tensorAssoc` of the proofs is the
associator of the official monoidal category. -/
theorem toRep_tensorAssoc : (toRep G).mapIso (AlgebraicRep.tensorAssoc V W U) =
    α_ ((toRep G).obj U) ((toRep G).obj V) ((toRep G).obj W) := rfl

/-- **The unit.** The isomorphism `Canon.AlgebraicRep.tensorLeftUnit` of the proofs is the left
unitor of the official monoidal category. -/
theorem toRep_tensorLeftUnit : (toRep G).mapIso (AlgebraicRep.tensorLeftUnit V) =
    λ_ ((toRep G).obj V) := rfl

/-- **Symmetry.** The isomorphism `Canon.AlgebraicRep.tensorComm` of the proofs is the official
braiding. -/
theorem toRep_tensorComm : (toRep G).mapIso (AlgebraicRep.tensorComm V W) =
    β_ ((toRep G).obj V) ((toRep G).obj W) := rfl

/-- **External tensor products.** For morphisms `α` and `β` from a group functor to two group
functors the external tensor product of the proofs is the official one. -/
theorem toRep_externalProduct {k : Type u} [Field k] {G G₁ G₂ : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    (α : G ⟶ G₁) (β : G ⟶ G₂) :
    FactorizationHomology.Bridge.externalProduct α β ⋙
        (Functor.whiskeringRight _ _ _).obj (toRep G) =
      toRep G₁ ⋙ Rep.externalProduct α β ⋙ (Functor.whiskeringLeft _ _ _).obj (toRep G₂) := rfl

end Published2.Links.GroupFunctor
