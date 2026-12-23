import Canon.Lemmas.Bicategory.IdentityHomomorphism
import Canon.Lemmas.Bicategory.IdentityHomomorphismHTA2
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Monoidal

/-!
# The inclusion of marked objects

The inclusion of the marked objects of a restriction of a monoidal bicategory `C` is a monoidal
homomorphism. Its cells are those of the identity of `C`.

## Main definitions

* `FurtherProofs.EmergentFermions.Restriction.inclusion`: the inclusion.
-/

universe x w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions.Restriction

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} (R : Restriction.{x} MC)

/-- Forgetting the marks. -/
def forget : R.Obj ⥤ᵖ M where
  obj X := X.obj
  map f := Hom.hom f
  map₂ η := Cell.val η
  mapId X := Iso.refl (𝟙 X.obj)
  mapComp f g := Iso.refl (Hom.hom f ≫ Hom.hom g)
  map₂_whisker_left f _ _ η := (Pseudofunctor.id M).map₂_whisker_left (Hom.hom f) (Cell.val η)
  map₂_whisker_right η h := (Pseudofunctor.id M).map₂_whisker_right (Cell.val η) (Hom.hom h)
  map₂_associator f g h :=
    (Pseudofunctor.id M).map₂_associator (Hom.hom f) (Hom.hom g) (Hom.hom h)
  map₂_left_unitor f := (Pseudofunctor.id M).map₂_left_unitor (Hom.hom f)
  map₂_right_unitor f := (Pseudofunctor.id M).map₂_right_unitor (Hom.hom f)

/-- The identity homomorphism, whose cells are those of the inclusion. -/
abbrev idData (MC : MonoidalBicategory M) := SymBicatId.monoidalId MC.tensorUnit

/-- The cells of the inclusion. -/
def inclusionData : MonoidalHomomorphismData R.monoidal.tensorUnit MC.tensorUnit where
  toPseudofunctor := R.forget
  χ := Pseudofunctor.equivalenceOfApp
    (F := (R.forget.prod R.forget).comp MC.tensor)
    (G := R.tensor.comp R.forget)
    (fun X => Bicategory.Equivalence.id (MC.tensorObj X.1.obj X.2.obj))
    (fun f => (idData MC).χ.hom.naturality (pair f.1 f.2))
    (fun η => (idData MC).χ.hom.naturality_naturality (pair₂ η.1 η.2))
    (fun X => (idData MC).χ.hom.naturality_id (X.1.obj, X.2.obj))
    (fun f g => (idData MC).χ.hom.naturality_comp (pair f.1 f.2) (pair g.1 g.2))
  ι := (idData MC).ι
  ω X Y Z := (idData MC).ω X.obj Y.obj Z.obj
  ω_naturality f g h := (idData MC).ω_naturality (Hom.hom f) (Hom.hom g) (Hom.hom h)
  γ X := (idData MC).γ X.obj
  γ_naturality f := (idData MC).γ_naturality (Hom.hom f)
  δ X := (idData MC).δ X.obj
  δ_naturality f := (idData MC).δ_naturality (Hom.hom f)

/-- **The inclusion of marked objects.** -/
def inclusion : MonoidalHomomorphism R.monoidal MC :=
  MonoidalHomomorphism.ofData R.inclusionData
    (fun X Y Z W => SymBicatId.monoidalId_hta1 MC X.obj Y.obj Z.obj W.obj)
    (fun X Y => SymBicatId.monoidalId_hta2 MC X.obj Y.obj)

end FurtherProofs.EmergentFermions.Restriction

end
