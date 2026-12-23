/-
The points of the character stack with trivial torsor are the points of the representation functor.
-/
import Canon.Other.Proofs.CharacterVariety.CharacterStack
import Canon.Published3.CharacterStack.RepresentationPrestack

/-!
# The points of the character stack and the representation functor

Sheaves on the character stack are given in the proofs on the category of its trivialised points.
This is the official category of the points of the representation functor and their conjugations.

## Main results

* `Published3.Links.RepresentationPrestack.pointEquiv`,
  `Published3.Links.RepresentationPrestack.homEquiv`: the points and the arrows.
* `Published3.Links.RepresentationPrestack.equivalence`: the categories.
* `Published3.Links.RepresentationPrestack.ringFunctor_eq`: the projections to the rings.
-/

open CategoryTheory

universe u

namespace Published3.Links.RepresentationPrestack

open Canon (CharacterStackPoint)

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {Γ : Type u} [Group Γ]

/-- **The trivialised points of the character stack** are the points of the representation functor,
with the same algebra and the same representation. -/
def pointEquiv : CharacterStackPoint G Γ ≃ RepresentationPoint G Γ where
  toFun p := ⟨p.ring, p.hom⟩
  invFun p := ⟨p.ring, p.rep⟩

/-- **The arrows between the points** are the official ones, with the same map of algebras and the
same conjugating element. -/
def homEquiv (p q : CharacterStackPoint G Γ) :
    CharacterStackPoint.Hom p q ≃ RepresentationPoint.Hom (pointEquiv p) (pointEquiv q) where
  toFun f := ⟨f.ringHom, f.conj, f.conj_hom⟩
  invFun f := ⟨f.map, f.elt, f.conj⟩

variable (G Γ)

/-- **The category of the points** is the official one. -/
def equivalence : CharacterStackPoint G Γ ≌ RepresentationPoint G Γ where
  functor := { obj := pointEquiv, map := fun {p q} f => homEquiv p q f }
  inverse :=
    { obj := pointEquiv.symm
      map := fun {p q} f => (homEquiv (pointEquiv.symm p) (pointEquiv.symm q)).symm f }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.comp_id _

/-- **The functor to the rings** is the projection of the official category to the algebras. -/
theorem ringFunctor_eq : CharacterStackPoint.ringFunctor G Γ =
    (equivalence G Γ).functor ⋙ (representationPrestack G Γ).p ⋙
      forget₂ (CommAlgCat.{u} k) CommRingCat.{u} :=
  rfl

end Published3.Links.RepresentationPrestack
