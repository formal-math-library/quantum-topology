/-
An odd object of the centre with its square, and its images along monoidal homomorphisms.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.OverTensorFamily
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.TensorProduct
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Image

/-!
# Odd objects of the centre

An odd pair consists of two half-braided objects, the unit and the odd object, of products of the
odd object with both, and of an endomorphism of the odd object, the fermion. As for half-braidings,
images along monoidal homomorphisms need the cells only, not their laws.

* `FurtherProofs.EmergentFermions.BraidingCells.ImageData`: an image of a half-braiding as data.
* `FurtherProofs.EmergentFermions.OddCells`: the cells of an odd pair.
* `FurtherProofs.EmergentFermions.OddCells.IsImage`: images along monoidal homomorphisms.
* `FurtherProofs.EmergentFermions.OddCells.Hom`: 1-morphisms between odd pairs.
* `FurtherProofs.EmergentFermions.OddPair`, `FurtherProofs.EmergentFermions.OddPair.Hom`: odd
  pairs in the centre.
-/

universe w w₁ v v₁ u u₁

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u} [Bicategory.{w, v} D]

/-- The equivalence and the squares that make a half-braiding the image of another one. -/
structure BraidingCells.ImageData {S : TensorAssociator B} {S' : TensorAssociator D}
    {U : TensorUnit S} {U' : TensorUnit S'} (H : MonoidalHomomorphismData U U') {a : B} {z : D}
    (X : BraidingCells S a) (Z : BraidingCells S' z) where
  /-- The equivalence. -/
  hom : z ⟶ H.obj a
  isEquivalence : Bicategory.IsEquivalence hom
  /-- The squares. -/
  squares : BraidSquares H hom X.app Z.app
  natural : SquaresNatural squares X.squares Z.squares
  monoidal : SquaresMonoidal squares X.monoidality Z.monoidality

/-- The cells of the half-braidings of a unit and an odd object, of the products of both with the
odd object and of an endomorphism of the odd object. -/
structure OddCells (S : TensorAssociator B) where
  /-- The unit. -/
  unit : B
  /-- The odd object. -/
  odd : B
  /-- The half-braiding of the unit. -/
  unitCells : BraidingCells S unit
  /-- The half-braiding of the odd object. -/
  oddCells : BraidingCells S odd
  /-- The product of the unit and the odd object. -/
  act : S.tensorObj unit odd ⟶ odd
  /-- The cells of this product. -/
  actCell : CellOver S (tensorFamily unitCells.app oddCells.app) oddCells.app act
  /-- The square of the odd object. -/
  mul : S.tensorObj odd odd ⟶ unit
  /-- The cells of the square. -/
  mulCell : CellOver S (tensorFamily oddCells.app oddCells.app) unitCells.app mul
  /-- The fermion at the odd object. -/
  loop : odd ⟶ odd
  /-- The cells of the fermion. -/
  loopCell : CellOver S oddCells.app oddCells.app loop

namespace OddCells

variable {S : TensorAssociator B} {S' : TensorAssociator D} {U : TensorUnit S} {U' : TensorUnit S'}

/-- The cells of an odd pair in the target of a monoidal homomorphism are the images of some in the
source. -/
def IsImage (H : MonoidalHomomorphismData U U') (X : OddCells S) (Z : OddCells S') : Prop :=
  ∃ (E : X.unitCells.ImageData H Z.unitCells) (E' : X.oddCells.ImageData H Z.oddCells)
    (na : Z.act ≫ E'.hom ≅ H.tensorEnd E.hom E'.hom ≫ H.map X.act)
    (nm : Z.mul ≫ E.hom ≅ H.tensorEnd E'.hom E'.hom ≫ H.map X.mul)
    (nl : Z.loop ≫ E'.hom ≅ E'.hom ≫ H.map X.loop),
    CellsOver (tensorBraidSquares E.squares E'.squares) E'.squares na X.actCell Z.actCell ∧
    CellsOver (tensorBraidSquares E'.squares E'.squares) E.squares nm X.mulCell Z.mulCell ∧
    CellsOver E'.squares E'.squares nl X.loopCell Z.loopCell

/-- A 1-morphism between odd pairs that absorbs the fermions: the units agree, it respects their
products with the odd objects, and the square of the first odd object is a retract of that of the
second one. -/
structure Hom (X X' : OddCells S) where
  /-- The 1-morphism of the units. -/
  onUnit : X.unit ⟶ X'.unit
  isEquivalence : Bicategory.IsEquivalence onUnit
  /-- The cells over the 1-morphism of the units. -/
  unitCell : CellOver S X.unitCells.app X'.unitCells.app onUnit
  unit_natural : CellNatural X.unitCells.squares X'.unitCells.squares unitCell
  unit_monoidal : CellMonoidal X.unitCells.monoidality X'.unitCells.monoidality unitCell
  /-- The 1-morphism of the odd objects. -/
  onOdd : X.odd ⟶ X'.odd
  /-- The cells over the 1-morphism of the odd objects. -/
  oddCell : CellOver S X.oddCells.app X'.oddCells.app onOdd
  odd_natural : CellNatural X.oddCells.squares X'.oddCells.squares oddCell
  odd_monoidal : CellMonoidal X.oddCells.monoidality X'.oddCells.monoidality oddCell
  /-- The products with the units. -/
  act : X.act ≫ onOdd ≅ S.tensorHom onUnit onOdd ≫ X'.act
  act_compatible : CellCompatible (compCell X.actCell oddCell)
    (compCell (tensorCell unitCell oddCell) X'.actCell) act.hom
  /-- The squares of the odd objects. -/
  mul : Retract (X.mul ≫ onUnit) (S.tensorHom onOdd onOdd ≫ X'.mul)
  mul_compatible : CellCompatible (compCell X.mulCell unitCell)
    (compCell (tensorCell oddCell oddCell) X'.mulCell) mul.i
  mul_compatible' : CellCompatible (compCell (tensorCell oddCell oddCell) X'.mulCell)
    (compCell X.mulCell unitCell) mul.r
  /-- The 1-morphism absorbs the first fermion. -/
  absorb : X.loop ≫ onOdd ≅ onOdd
  absorb_compatible : CellCompatible (compCell X.loopCell oddCell) oddCell absorb.hom
  /-- The 1-morphism absorbs the second fermion. -/
  absorb' : onOdd ≫ X'.loop ≅ onOdd
  absorb'_compatible : CellCompatible (compCell oddCell X'.loopCell) oddCell absorb'.hom

end OddCells

/-- An odd object of the centre with its products and the fermion. -/
structure OddPair {MD : MonoidalBicategory D} (L : TensorLaws MD) where
  /-- The unit. -/
  unit : HalfBraided MD
  /-- The odd object. -/
  odd : HalfBraided MD
  /-- The product of the unit and the odd object. -/
  act : L.tensor.obj (unit, odd) ⟶ odd
  isEquivalence_act : Bicategory.IsEquivalence act
  /-- The square of the odd object. -/
  mul : L.tensor.obj (odd, odd) ⟶ unit
  isEquivalence_mul : Bicategory.IsEquivalence mul
  /-- The fermion at the odd object. -/
  loop : odd ⟶ odd

namespace OddPair

variable {MD : MonoidalBicategory D} {L : TensorLaws MD}

/-- The cells of an odd pair. -/
def cells (X : OddPair L) : OddCells MD.toTensorAssociator where
  unit := X.unit.obj
  odd := X.odd.obj
  unitCells := X.unit.braiding.cells
  oddCells := X.odd.braiding.cells
  act := TwoHalfBraiding.Hom.hom X.act
  actCell := TwoHalfBraiding.Hom.cell X.act
  mul := TwoHalfBraiding.Hom.hom X.mul
  mulCell := TwoHalfBraiding.Hom.cell X.mul
  loop := TwoHalfBraiding.Hom.hom X.loop
  loopCell := TwoHalfBraiding.Hom.cell X.loop

/-- A 1-morphism between odd pairs in the centre, as for their cells. -/
structure Hom (X X' : OddPair L) where
  /-- The 1-morphism of the units. -/
  onUnit : X.unit ⟶ X'.unit
  isEquivalence : Bicategory.IsEquivalence onUnit
  /-- The 1-morphism of the odd objects. -/
  onOdd : X.odd ⟶ X'.odd
  /-- The products with the units. -/
  act : X.act ≫ onOdd ≅ L.tensor.map (onUnit ×ₘ onOdd) ≫ X'.act
  /-- The squares of the odd objects. -/
  mul : Retract (X.mul ≫ onUnit) (L.tensor.map (onOdd ×ₘ onOdd) ≫ X'.mul)
  /-- The 1-morphism absorbs the first fermion. -/
  absorb : X.loop ≫ onOdd ≅ onOdd
  /-- The 1-morphism absorbs the second fermion. -/
  absorb' : onOdd ≫ X'.loop ≅ onOdd

end OddPair

end FurtherProofs.EmergentFermions
