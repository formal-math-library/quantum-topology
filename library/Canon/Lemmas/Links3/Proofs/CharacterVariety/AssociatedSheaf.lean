/-
The sheaf of a representation on the character stack and the official associated sheaf.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Representations.Equivalence
import Canon.Lemmas.Links3.Proofs.CharacterVariety.QuasicoherentSheaf
import Canon.Lemmas.Links3.Proofs.CharacterVariety.RepresentationPrestack
import Canon.Published3.CharacterStack.AssociatedSheaf

/-!
# The sheaf of a representation on the character stack

For an affine group scheme `G = Spec H`, the proofs attach to every algebraic representation of the
group functor `G` a quasi-coherent sheaf on the character stack of a group `Γ`.  The official
associated sheaf starts from a comodule over `H`.

## Main results

* `Published3.Links.AssociatedSheaf.repEquivalence`: the representations of the proofs are the
  comodules.
* `Published3.Links.AssociatedSheaf.toStack`: the official sheaves as sheaves of the proofs.
* `Published3.Links.AssociatedSheaf.repPresheaf_eq`,
  `Published3.Links.AssociatedSheaf.repSheaf_eq`: under these identifications the sheaf of a
  representation is the official one.
-/

open CategoryTheory AffineGroup
open Canon (AlgebraicRep CharacterStackPoint CharacterStackQCoh)

universe u

noncomputable section

namespace Published3.Links.AssociatedSheaf

section Sheaves

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (Γ : Type u) [Group Γ]

/-- The official sheaves on the quotient of the representations, on the points of the proofs: the
modules and the maps between them stay. -/
def reindex : (representationPrestack G Γ).QCoh ⥤ (QuasicoherentSheaf.points G Γ).QCoh where
  obj N :=
    { module p := N.module (RepresentationPrestack.pointEquiv p)
      map {p q} f := N.map (RepresentationPrestack.homEquiv p q f)
      map_id p := N.map_id (RepresentationPrestack.pointEquiv p)
      map_comp {p q r} f g := N.map_comp (RepresentationPrestack.homEquiv p q f)
        (RepresentationPrestack.homEquiv q r g)
      cartesian {p q} f := N.cartesian (RepresentationPrestack.homEquiv p q f) }
  map α := ⟨fun p => α.1 (RepresentationPrestack.pointEquiv p),
    fun {p q} f => α.2 (RepresentationPrestack.homEquiv p q f)⟩

/-- The official sheaves on the quotient of the representations as sheaves on the character
stack. -/
def toStack : (representationPrestack G Γ).QCoh ⥤ CharacterStackQCoh G Γ :=
  reindex G Γ ⋙ (QuasicoherentSheaf.equivalence G Γ).functor

end Sheaves

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- **The algebraic representations** of the group functor of `Spec H` are the comodules over `H`:
the functor of points is the one of the proofs. -/
def repEquivalence : Comod.{u, u, u} k H ≌ AlgebraicRep (points k H) :=
  FactorizationHomology.Bridge.comodRepEquivalence k H

variable {k H} (Γ : Type u) [Group Γ]

/-- **The presheaf of a representation** is the one of the official associated sheaf. -/
theorem repPresheaf_eq (V : Comod.{u, u, u} k H) :
    CharacterStackPoint.repPresheaf (Γ := Γ) ((repEquivalence k H).functor.obj V) =
      ((toStack (points k H) Γ).obj ((associatedSheaf Γ).obj V)).obj :=
  rfl

/-- **The functor from the representations to the sheaves** is the official associated sheaf. -/
theorem repSheaf_eq : (repEquivalence k H).functor ⋙ CharacterStackPoint.repSheaf Γ =
    associatedSheaf Γ ⋙ toStack (points k H) Γ :=
  rfl

end Published3.Links.AssociatedSheaf

end
