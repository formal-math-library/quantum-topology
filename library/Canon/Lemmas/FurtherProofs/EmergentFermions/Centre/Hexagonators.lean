/-
The braiding and the hexagonators of half-braided objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.BraidingCompatible
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CrossHexagon
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CrossMonoidality
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CrossSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Monoidal

/-!
# The braiding of half-braided objects

The braiding of two half-braided objects is the half-braiding of the first at the second. Its
hexagonators are the monoidality cell of the half-braiding of the first object, and the comparison
of a composite half-braiding with its factors.

## Main definitions

* `FurtherProofs.EmergentFermions.CentreLaws.braid`: the braiding.
* `FurtherProofs.EmergentFermions.CentreLaws.hexagonators`.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C}

/-- A composite with two inverses at its ends cancelled. -/
def cancelEnds {B : Type*} [Bicategory B] {o p q r s t : B} {a' : o ⟶ p} {a : p ⟶ o}
    (ε : a' ≫ a ≅ 𝟙 o) (f : o ⟶ q) (m : q ⟶ r) (g : r ⟶ s) {b : s ⟶ t} {b' : t ⟶ s}
    (η : 𝟙 s ≅ b ≫ b') : a' ≫ (a ≫ f ≫ m ≫ g ≫ b) ≫ b' ≅ f ≫ m ≫ g :=
  Iso.refl _ ≪⊗≫ whiskerRightIso ε (f ≫ m ≫ g ≫ b ≫ b') ≪⊗≫
    whiskerLeftIso (f ≫ m ≫ g) η.symm ≪⊗≫ Iso.refl _

/-- The components of a half-braiding are equivalences. -/
theorem isEquivalence_app {a : C} (h : TwoHalfBraiding MC a) (x : C) :
    Bicategory.IsEquivalence (h.app x) := by
  obtain ⟨e, he⟩ := h.isEquivalence x
  exact (show e.hom = h.app x from he) ▸ ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩

namespace CentreLaws

variable (L : CentreLaws MC)

/-- The half-braiding of one half-braided object at another is a 1-morphism of the centre. -/
def braidApp (X Y : HalfBraided MC) : L.tensor.obj (X, Y) ⟶ L.tensor.obj (Y, X) :=
  ⟨X.braiding.app Y.obj, braidingCell X.braiding.squares X.braiding.monoidality Y.braiding.app,
    braidingCell_cellNatural X.braiding Y.braiding.squares, L.braiding X.braiding Y.braiding⟩

theorem isEquivalence_braidApp (X Y : HalfBraided MC) :
    Bicategory.IsEquivalence (L.braidApp X Y) :=
  isEquivalence_of_below _ (isEquivalence_app X.braiding Y.obj)

/-- The braiding of half-braided objects is the half-braiding of the first at the second. -/
def braid : Braiding L.tensorAssociator :=
  Pseudofunctor.equivalenceOfApp
    (fun X => .mkOfAdjointifyCounit (f := L.braidApp X.1 X.2)
      (L.isEquivalence_braidApp X.1 X.2).choose_spec.1.some
      (L.isEquivalence_braidApp X.1 X.2).choose_spec.2.some)
    (fun {X _} f => HalfBraided.isoMk (crossSquare X.1.braiding.squares
      (TwoHalfBraiding.Hom.cell f.1) (TwoHalfBraiding.Hom.hom f.2))
      (cellCompatible_crossSquare f.1 f.2))
    (fun η => Subtype.ext (crossSquare_naturality η.1.2 η.2.1))
    (fun X => Subtype.ext (by
      have h : (((Bicategory.Prod.swap C C).toPseudofunctor.comp MC.tensor).mapId
          (X.1.obj, X.2.obj)).hom = (MC.tensorIdIso X.2.obj X.1.obj).hom :=
        (congrArg (· ≫ (MC.tensorIdIso X.2.obj X.1.obj).hom)
          (MC.tensor.map₂_id (𝟙 (X.2.obj, X.1.obj)))).trans (Category.id_comp _)
      exact (congrArg (fun t => _ ≫ X.1.braiding.app X.2.obj ◁ t) h).trans
        (crossSquare_mapId X.1.braiding X.2.obj)))
    (fun {X _ _} f g => Subtype.ext (by
      have h : (((Bicategory.Prod.swap C C).toPseudofunctor.comp MC.tensor).mapComp
          (pair f.1 f.2) (pair g.1 g.2)).hom =
          (tensorator MC.tensor (TwoHalfBraiding.Hom.hom f.2) (TwoHalfBraiding.Hom.hom g.2)
            (TwoHalfBraiding.Hom.hom f.1) (TwoHalfBraiding.Hom.hom g.1)).inv :=
        (congrArg (· ≫ (MC.tensor.mapComp (pair f.2 f.1) (pair g.2 g.1)).hom)
          (MC.tensor.map₂_id (pair f.2 f.1 ≫ pair g.2 g.1))).trans (Category.id_comp _)
      exact (congrArg (fun t => _ ≫ X.1.braiding.app X.2.obj ◁ t) h).trans
        (crossSquare_mapComp f.1 g.1 (TwoHalfBraiding.Hom.hom f.2)
          (TwoHalfBraiding.Hom.hom g.2))))

/-- The hexagonators of half-braided objects: the monoidality cells of half-braidings, and the
composite half-braidings. -/
def hexagonators : Hexagonators L.braid where
  hexR X Y Z := HalfBraided.isoMk (X.braiding.monoidality Y.obj Z.obj)
    (L.cellCompatible_monoidality X.braiding Y.braiding Z.braiding)
  hexR_naturality f g h := Subtype.ext (monoidality_crossSquare f (TwoHalfBraiding.Hom.hom g)
    (TwoHalfBraiding.Hom.hom h))
  hexS X Y Z := HalfBraided.isoMk (hexagonCell X.braiding.app Y.braiding.app Z.obj)
    ((congrArg (fun t => CellCompatible (HigherFusion.compCell _ (HigherFusion.compCell t _)) _ _)
      (L.braidingCell_composite X.braiding Y.braiding Z.braiding
        (TwoHalfBraiding.Hom.cell (L.tensorAssociator.assocInvApp X Z Y))
        (L.tensorAssociator.assocUnitIso X Z Y).hom.2)).mpr
      (cancelEnds (L.tensorAssociator.assocCounitIso X Y Z)
        (L.tensorAssociator.tensorHom (𝟙 X) (L.braidApp Y Z))
        (L.tensorAssociator.assocInvApp X Z Y)
        (L.tensorAssociator.tensorHom (L.braidApp X Z) (𝟙 Y))
        (L.tensorAssociator.assocUnitIso Z X Y)).hom.2)
  hexS_naturality f g h := Subtype.ext (hexagonCell_crossSquare f g (TwoHalfBraiding.Hom.hom h))

end CentreLaws

end FurtherProofs.EmergentFermions
end
