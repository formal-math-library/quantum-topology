/-
Comodules over a commutative Hopf algebra and representations, in the proofs and officially.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Representations.Equivalence
import Canon.Lemmas.Links2.Proofs.GroupFunctor.Tensor
import Canon.Published2.GroupFunctor.ComodEquivalence

/-!
# Comodules and representations

Let `H` be a commutative Hopf algebra over a field.  The proofs compare the comodules over `H` with
the representations of its functor of points.  Their functors, their equivalence and its monoidal
structure are the official ones, by the equivalence `Published2.Links.GroupFunctor.toRep` from the
representations of the proofs to the official representations.

## Main results

* `Published2.Links.GroupFunctor.affineGroupPoints_eq`: the functors of points agree.
* `Published2.Links.GroupFunctor.comodToRep_comp_toRep`, `repToComod_eq`: the representation of a
  comodule and the comodule of a representation agree.
* `Published2.Links.GroupFunctor.comodRepEquivalence_eq`: so do the two equivalences.
* `Published2.Links.GroupFunctor.comodTensorIso_eq`, `comodUnitIso_eq`: so do their monoidal
  structures.
-/

universe u

open CategoryTheory MonoidalCategory

noncomputable section

namespace Published2.Links.GroupFunctor

open Published2.GroupFunctor FactorizationHomology.Bridge

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- **Functors of points agree.** For every commutative Hopf algebra `H` over a field the functor
`Canon.affineGroupPoints k H` of the proofs is the functor of points of `Spec H`. -/
theorem affineGroupPoints_eq : Canon.affineGroupPoints k H = AffineGroup.points k H := rfl

/-- **The representation of a comodule.** For every commutative Hopf algebra over a field the
functor `comodToRep` of the proofs is the official functor from comodules to representations. -/
theorem comodToRep_comp_toRep :
    comodToRep k H ⋙ toRep (Canon.affineGroupPoints k H) = Rep.ofComod k H := rfl

/-- **The comodule of a representation.** For every commutative Hopf algebra over a field the
functor `repToComod` of the proofs is the official functor from representations to comodules. -/
theorem repToComod_eq :
    repToComod k H = toRep (Canon.affineGroupPoints k H) ⋙ Rep.toComod k H := rfl

/-- **The equivalence of comodules and representations.** For every commutative Hopf algebra over a
field the equivalence `comodRepEquivalence` of the proofs is the official one: the functors in both
directions agree, and so do the isomorphisms from a representation to that of its comodule. -/
theorem comodRepEquivalence_eq :
    (comodRepEquivalence k H).functor ⋙ toRep (Canon.affineGroupPoints k H) =
        (Rep.comodEquivalence k H).functor ∧
      (comodRepEquivalence k H).inverse =
        toRep (Canon.affineGroupPoints k H) ⋙ (Rep.comodEquivalence k H).inverse ∧
      ∀ V, (toRep (Canon.affineGroupPoints k H)).mapIso
          ((comodRepEquivalence k H).counitIso.app V) =
        (Rep.comodEquivalence k H).counitIso.app ((toRep (Canon.affineGroupPoints k H)).obj V) :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- **Tensor products of comodules.** For any two comodules the isomorphism `comodTensorIso` of the
proofs, from the representation of their tensor product to the tensor product of their
representations, is the one of the official monoidal functor. -/
theorem comodTensorIso_eq (V W : Comod.{u, u, u} k H) :
    (toRep (Canon.affineGroupPoints k H)).mapIso (comodTensorIso k H V W) =
      (Functor.Monoidal.μIso (Rep.ofComod k H) V W).symm := rfl

/-- **The unit comodule.** The isomorphism `comodUnitIso` of the proofs, from the representation of
the unit comodule to the trivial representation, is the one of the official monoidal functor. -/
theorem comodUnitIso_eq :
    (toRep (Canon.affineGroupPoints k H)).mapIso (comodUnitIso k H) =
      (Functor.Monoidal.εIso (Rep.ofComod k H)).symm := rfl

end Published2.Links.GroupFunctor
