/-
Central homomorphisms that extend by trivialisations at the unit.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.Trivialisation
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.TrivialisedCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.FullCentral
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.FullNatural
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.UnitExtension

/-!
# Central homomorphisms that extend by trivialisations at the unit

Let every mark of a restriction have an opposite one. Half-braided objects among the marked objects
whose double half-braidings with the unit, with both its marks, are trivialised extend to all
1-morphisms between marked objects. So do the 1-morphisms between them that commute with the
trivialisations, and central homomorphisms.

## Main definitions

* `FurtherProofs.EmergentFermions.Restriction.fullBraided`: extended half-braided objects.
* `FurtherProofs.EmergentFermions.Restriction.fullHom`: extended 1-morphisms of the centre.
* `FurtherProofs.EmergentFermions.Restriction.trivialisedCentral`: extended central homomorphisms.
-/

universe x w v u w₁ v₁ u₁

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions.Restriction

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {R : Restriction.{x} MC}
  {U : CentreUnit MC}

variable (U) in
/-- The unit with a mark, among all 1-morphisms between marked objects. -/
def fullUnit (u : R.Mark MC.tensorUnit.unit) : HalfBraided R.full.monoidal :=
  unitWith (R := R.full) (u := u) (U := U) ⟨fun _ => trivial, fun _ _ _ => trivial⟩

variable (U) in
/-- The identity of the unit with two marks is a 1-morphism of the centre. -/
def changeUnitMark (u u' : R.Mark MC.tensorUnit.unit) : fullUnit U u ⟶ fullUnit U u' where
  hom := changeMark u u'
  cell y := iso (idCell U.braiding.app y.obj)
  natural g := Cell.ext (cellNatural_idCell U.braiding.squares (Hom.hom g))
  monoidal y z := Cell.ext (cellMonoidal_idCell U.braiding.monoidality y.obj z.obj)

variable {u : R.Mark MC.tensorUnit.unit} {h₀ : R.Admits R.unitObj U.braiding}
  {h₁ : R.Admits ⟨MC.tensorUnit.unit, u⟩ U.braiding} [∀ a b : M, Preadditive (a ⟶ b)]
  {P : R.Parity} {k : Type*} [Field k] [∀ a b : M, Linear k (a ⟶ b)] (hC : MC.IsLinear k)
  (hu : P.Opposite R.unitMark u)

section Objects

variable {X X' : HalfBraided R.monoidal}
  {q : (MarkedBraiding.ofHalfBraiding X.braiding).Extension}
  {q' : (MarkedBraiding.ofHalfBraiding X'.braiding).Extension}
  {t₀ : X.braiding.app (unitWith h₀).obj ≫ (unitWith h₀).braiding.app X.obj ≅ 𝟙 _}
  {t₁ : X.braiding.app (unitWith h₁).obj ≫ (unitWith h₁).braiding.app X.obj ≅ 𝟙 _}
  {t₀' : X'.braiding.app (unitWith h₀).obj ≫ (unitWith h₀).braiding.app X'.obj ≅ 𝟙 _}
  {t₁' : X'.braiding.app (unitWith h₁).obj ≫ (unitWith h₁).braiding.app X'.obj ≅ 𝟙 _}

/-- An extended half-braided object. -/
def fullBraided (q : (MarkedBraiding.ofHalfBraiding X.braiding).Extension) :
    HalfBraided R.full.monoidal :=
  ⟨⟨X.obj.obj, X.obj.mark⟩, fullBraiding q⟩

/-- A trivialisation of the double half-braiding with the unit, among all 1-morphisms. -/
def fullIso {u : R.Mark MC.tensorUnit.unit} {h : R.Admits ⟨MC.tensorUnit.unit, u⟩ U.braiding}
    (q : (MarkedBraiding.ofHalfBraiding X.braiding).Extension)
    (t : X.braiding.app (unitWith h).obj ≫ (unitWith h).braiding.app X.obj ≅ 𝟙 _) :
    (fullBraided q).braiding.app (fullUnit U u).obj ≫
      (fullUnit U u).braiding.app (fullBraided q).obj ≅ 𝟙 _ :=
  iso (isoBelow (R := R) t)

/-- A 1-morphism below, among all. -/
def fullMap (q : (MarkedBraiding.ofHalfBraiding X.braiding).Extension)
    (q' : (MarkedBraiding.ofHalfBraiding X'.braiding).Extension) (f : X ⟶ X') :
    (fullBraided q).obj ⟶ (fullBraided q').obj :=
  ⟨Hom.hom (R := R) (TwoHalfBraiding.Hom.hom f), trivial⟩

/-- The cells over a 1-morphism of the centre, among all 1-morphisms. -/
def fullMapCell (q : (MarkedBraiding.ofHalfBraiding X.braiding).Extension)
    (q' : (MarkedBraiding.ofHalfBraiding X'.braiding).Extension) (f : X ⟶ X') :
    CellOver R.full.monoidal.toTensorAssociator (fullBraided q).braiding.app
      (fullBraided q').braiding.app (fullMap q q' f) :=
  fun y => iso (isoBelow (R := R) (TwoHalfBraiding.Hom.cell f ⟨y.obj, y.mark⟩))

set_option backward.isDefEq.lazyWhnfCore false in
omit [∀ a b : M, Preadditive (a ⟶ b)] in
theorem cellMonoidal_fullMapCell (f : X ⟶ X') : CellMonoidal (fullBraided q).braiding.monoidality
    (fullBraided q').braiding.monoidality (fullMapCell q q' f) := fun y z =>
  Cell.ext (congrArg (Cell.val (R := R))
    (TwoHalfBraiding.Hom.monoidal f ⟨y.obj, y.mark⟩ ⟨z.obj, z.mark⟩))

set_option backward.isDefEq.lazyWhnfCore false in
include hC hu in
theorem cellNatural_fullMapCell (hq : q.Joins t₀ t₁) (hq' : q'.Joins t₀' t₁') (f : X ⟶ X')
    (hf₀ : SquareComm (doubleSquare f (unitWith h₀)) (idNat _) t₀.hom t₀'.hom)
    (hf₁ : SquareComm (doubleSquare f (unitWith h₁)) (idNat _) t₁.hom t₁'.hom) :
    CellNatural (fullBraided q).braiding.squares (fullBraided q').braiding.squares
      (fullMapCell q q' f) := by
  refine cellNatural_full hC hu (cellMonoidal_fullMapCell f) (fun {y z} g hg => ?_) ?_
  · have e := fullBraiding_squares q g hg
    have e' := fullBraiding_squares q' g hg
    change _ ◁ _ ≫ (pasteNat ((fullBraiding q).squares g) _).hom =
      (pasteNat _ ((fullBraiding q').squares g)).hom ≫ _
    rw [e, e']
    exact Cell.ext (congrArg (Cell.val (R := R)) (TwoHalfBraiding.Hom.natural f
      (x := ⟨y.obj, y.mark⟩) (x' := ⟨z.obj, z.mark⟩) ⟨Hom.hom (R := R.full) g, hg⟩))
  · exact cellsCommute_of_trivialised (changeUnitMark U R.unitMark u) (t := fullIso q t₀)
      (t' := fullIso q' t₀') (u := fullIso q t₁) (u' := fullIso q' t₁')
      (Cell.ext (congrArg (Cell.val (R := R)) hf₀)) (Cell.ext (congrArg (Cell.val (R := R)) hf₁))
      (Cell.ext hq) (Cell.ext hq')

/-- **1-morphisms of the centre that commute with the trivialisations extend.** -/
def fullHom (hq : q.Joins t₀ t₁) (hq' : q'.Joins t₀' t₁') (f : X ⟶ X')
    (hf₀ : SquareComm (doubleSquare f (unitWith h₀)) (idNat _) t₀.hom t₀'.hom)
    (hf₁ : SquareComm (doubleSquare f (unitWith h₁)) (idNat _) t₁.hom t₁'.hom) :
    fullBraided q ⟶ fullBraided q' where
  hom := fullMap q q' f
  cell := fullMapCell q q' f
  natural := cellNatural_fullMapCell hC hu hq hq' f hf₀ hf₁
  monoidal := cellMonoidal_fullMapCell f

end Objects

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {K : CentralHomomorphism Br R.monoidal}
  {q : ∀ b, (MarkedBraiding.ofHalfBraiding (K.halfBraiding b)).Extension}
  {t₀ : Trivialisation K (unitWith h₀)} {t₁ : Trivialisation K (unitWith h₁)}
  (L : TensorLaws R.full.monoidal)
  (hq : ∀ b, (q b).Joins (X := (toHalfBraided K).obj b) (t₀.iso b) (t₁.iso b))

set_option backward.isDefEq.lazyWhnfCore false in
include hC hu L hq in
theorem cellNatural_fullTensorLift (b b' : Z) : CellNatural
    (tensorFamilySquares (fullBraiding (q b)).squares (fullBraiding (q b')).squares)
    (fullBraiding (q (MZ.tensorObj b b'))).squares (fullTensorLift K q b b') := by
  obtain ⟨T₀, hT₀, hT₀'⟩ := t₀.tensor b b'
  obtain ⟨T₁, hT₁, hT₁'⟩ := t₁.tensor b b'
  let W (b : Z) : HalfBraided R.full.monoidal := fullBraided (X := (toHalfBraided K).obj b) (q b)
  let X : HalfBraided R.full.monoidal := ⟨_, L.tensorBraiding (W b).braiding (W b').braiding⟩
  let T₀' : X.braiding.app (fullUnit U R.unitMark).obj ≫
      (fullUnit U R.unitMark).braiding.app X.obj ≅ 𝟙 _ := iso (isoBelow (R := R) T₀)
  let T₁' : X.braiding.app (fullUnit U u).obj ≫ (fullUnit U u).braiding.app X.obj ≅ 𝟙 _ :=
    iso (isoBelow (R := R) T₁)
  change CellNatural X.braiding.squares (W (MZ.tensorObj b b')).braiding.squares
    (fullTensorLift K q b b')
  refine cellNatural_full (X := X) (X' := W (MZ.tensorObj b b'))
    (s := (fullHomomorphism K.toMonoidalHomomorphism).χ.hom.app (b, b')) hC hu
    (cellMonoidal_fullTensorLift K q b b') (fun {y z} g hg => ?_) ?_
  · have e := fullBraiding_squares (q b) g hg
    have e₁ := fullBraiding_squares (q b') g hg
    have e₂ := fullBraiding_squares (q (MZ.tensorObj b b')) g hg
    change _ ◁ _ ≫ (pasteNat (tensorFamilySquares (fullBraiding (q b)).squares
      (fullBraiding (q b')).squares g) _).hom = (pasteNat _
        ((fullBraiding (q (MZ.tensorObj b b'))).squares g)).hom ≫ _
    unfold tensorFamilySquares
    beta_reduce
    rw [e, e₁, e₂]
    exact Cell.ext (congrArg (Cell.val (R := R)) (K.tensorLift_natural b b' (x := ⟨y.obj, y.mark⟩)
      (x' := ⟨z.obj, z.mark⟩) ⟨Hom.hom (R := R.full) g, hg⟩))
  · exact cellsCommute_of_trivialised (X := X) (X' := W (MZ.tensorObj b b'))
      (changeUnitMark U R.unitMark u) (t := T₀')
      (t' := fullIso (X := (toHalfBraided K).obj (MZ.tensorObj b b')) (q (MZ.tensorObj b b'))
        (t₀.iso (MZ.tensorObj b b'))) (u := T₁')
      (u' := fullIso (X := (toHalfBraided K).obj (MZ.tensorObj b b')) (q (MZ.tensorObj b b'))
        (t₁.iso (MZ.tensorObj b b')))
      (Cell.ext (congrArg (Cell.val (R := R)) hT₀'))
      (Cell.ext (congrArg (Cell.val (R := R)) hT₁'))
      (IsTensorTrivialisation.squareComm (W := W b) (W' := W b')
        (σ := changeUnitMark U R.unitMark u)
        (t := fullIso (X := (toHalfBraided K).obj b) (q b) (t₀.iso b))
        (t' := fullIso (X := (toHalfBraided K).obj b') (q b') (t₀.iso b'))
        (u := fullIso (X := (toHalfBraided K).obj b) (q b) (t₁.iso b))
        (u' := fullIso (X := (toHalfBraided K).obj b') (q b') (t₁.iso b'))
        (Cell.ext (congrArg (Cell.val (R := R)) hT₀)) (Cell.ext (congrArg (Cell.val (R := R)) hT₁))
        (Cell.ext (hq b)) (Cell.ext (hq b')))
      (Cell.ext (hq (MZ.tensorObj b b')))

include hC hu hq in
theorem cellNatural_fullCell {b b' : Z} (f : b ⟶ b') : CellNatural (fullBraiding (q b)).squares
    (fullBraiding (q b')).squares (fullCell K q f) :=
  cellNatural_fullMapCell (X := (toHalfBraided K).obj b) (X' := (toHalfBraided K).obj b') hC hu
    (hq b) (hq b') ((toHalfBraided K).map f) (t₀.naturality f) (t₁.naturality f)

/-- **Central homomorphisms with trivialisations at the two marks of the unit extend** to all
1-morphisms between marked objects. -/
def trivialisedCentral : CentralHomomorphism Br R.full.monoidal :=
  fullCentral K q (cellNatural_fullCell hC hu hq) (cellNatural_fullTensorLift hC hu L hq)

end FurtherProofs.EmergentFermions.Restriction
