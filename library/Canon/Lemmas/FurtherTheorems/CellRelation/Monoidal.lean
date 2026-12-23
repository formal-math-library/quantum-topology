/-
Relations between the cells of two bicategories which respect monoidal structures.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.Lemmas.FurtherTheorems.CellRelation.Transformation

/-!
# Relations which respect monoidal structures

Let `C` and `D` be monoidal bicategories and let the cells of `C` be related to those of `D`.  The
relation respects the monoidal structures if the tensor products of related cells are related, and
so are the associators, the unitors and the further cells of the structure at related cells.  Then
it relates any two composites of the same shape of cells built from these.

## Main definitions

* `FurtherTheorems.CellRelation.Tensor`, `FurtherTheorems.CellRelation.Unit`: related tensor products with
  associators, and related units with unitors.
* `FurtherTheorems.CellRelation.Pentagonator`, `FurtherTheorems.CellRelation.TwoUnitors`,
  `FurtherTheorems.CellRelation.Braided`: the further cells of a braided monoidal bicategory.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FurtherTheorems.CellRelation

variable {C : Type*} [Bicategory C] {D : Type*} [Bicategory D] (R : CellRelation C D)

/-- The tensor products `S` and `S'` with their associators are related: tensor products of related
cells are related, and so are the structure 2-cells of the tensor products and the cells of the
associators at related cells. -/
class Tensor (S : TensorAssociator C) (S' : TensorAssociator D) : Prop where
  obj (X Y : C) (X' Y' : D) [R.Obj X X'] [R.Obj Y Y'] : R.Obj (S.tensorObj X Y) (S'.tensorObj X' Y')
  hom {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) {X₁' X₂' Y₁' Y₂' : D} (f' : X₁' ⟶ X₂')
    (g' : Y₁' ⟶ Y₂') [R.Hom f f'] [R.Hom g g'] : R.Hom (S.tensorHom f g) (S'.tensorHom f' g')
  cell {X₁ X₂ Y₁ Y₂ : C} {f₁ f₂ : X₁ ⟶ X₂} {g₁ g₂ : Y₁ ⟶ Y₂} (η : f₁ ⟶ f₂) (θ : g₁ ⟶ g₂)
    {X₁' X₂' Y₁' Y₂' : D} {f₁' f₂' : X₁' ⟶ X₂'} {g₁' g₂' : Y₁' ⟶ Y₂'} (η' : f₁' ⟶ f₂')
    (θ' : g₁' ⟶ g₂') [R.Cell η η'] [R.Cell θ θ'] :
    R.Cell (S.tensor.map₂ (η ×ₘ θ : f₁ ×ₘ g₁ ⟶ f₂ ×ₘ g₂))
      (S'.tensor.map₂ (η' ×ₘ θ' : f₁' ×ₘ g₁' ⟶ f₂' ×ₘ g₂'))
  idIso (X Y : C) (X' Y' : D) [R.Obj X X'] [R.Obj Y Y'] :
    R.Iso (S.tensorIdIso X Y) (S'.tensorIdIso X' Y')
  tensorator {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (h : Y₁ ⟶ Y₂) (i : Y₂ ⟶ Y₃)
    {X₁' X₂' X₃' Y₁' Y₂' Y₃' : D} (f' : X₁' ⟶ X₂') (g' : X₂' ⟶ X₃') (h' : Y₁' ⟶ Y₂')
    (i' : Y₂' ⟶ Y₃') [R.Hom f f'] [R.Hom g g'] [R.Hom h h'] [R.Hom i i'] :
    R.Iso (tensorator S.tensor f g h i) (tensorator S'.tensor f' g' h' i')
  assocApp (X Y Z : C) (X' Y' Z' : D) [R.Obj X X'] [R.Obj Y Y'] [R.Obj Z Z'] :
    R.Hom (S.assocApp X Y Z) (S'.assocApp X' Y' Z')
  assocNat {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (h : Z₁ ⟶ Z₂)
    {X₁' X₂' Y₁' Y₂' Z₁' Z₂' : D} (f' : X₁' ⟶ X₂') (g' : Y₁' ⟶ Y₂') (h' : Z₁' ⟶ Z₂')
    [R.Hom f f'] [R.Hom g g'] [R.Hom h h'] : R.Iso (S.assocNat f g h) (S'.assocNat f' g' h')
  assocInvApp (X Y Z : C) (X' Y' Z' : D) [R.Obj X X'] [R.Obj Y Y'] [R.Obj Z Z'] :
    R.Hom (S.assocInvApp X Y Z) (S'.assocInvApp X' Y' Z')
  assocUnitIso (X Y Z : C) (X' Y' Z' : D) [R.Obj X X'] [R.Obj Y Y'] [R.Obj Z Z'] :
    R.Iso (S.assocUnitIso X Y Z) (S'.assocUnitIso X' Y' Z')
  assocCounitIso (X Y Z : C) (X' Y' Z' : D) [R.Obj X X'] [R.Obj Y Y'] [R.Obj Z Z'] :
    R.Iso (S.assocCounitIso X Y Z) (S'.assocCounitIso X' Y' Z')

attribute [local instance] Functor.obj Functor.map Functor.map₂ Functor.mapId Functor.mapComp
  Tensor.obj Tensor.hom Tensor.cell Tensor.idIso Tensor.tensorator

variable {S : TensorAssociator C} {S' : TensorAssociator D}

instance [R.Tensor S S'] {X₁ X₂ Y₁ Y₂ : C} {f₁ f₂ : X₁ ⟶ X₂} {g₁ g₂ : Y₁ ⟶ Y₂} (e : f₁ ≅ f₂)
    (i : g₁ ≅ g₂) {X₁' X₂' Y₁' Y₂' : D} {f₁' f₂' : X₁' ⟶ X₂'} {g₁' g₂' : Y₁' ⟶ Y₂'}
    (e' : f₁' ≅ f₂') (i' : g₁' ≅ g₂') [R.Iso e e'] [R.Iso i i'] :
    R.Iso (S.tensorHomIso e i) (S'.tensorHomIso e' i') :=
  ⟨(Tensor.cell e.hom i.hom e'.hom i'.hom).out, (Tensor.cell e.inv i.inv e'.inv i'.inv).out⟩

/-- The tensor products `F(-) ⊗ F(-)` of the values of related pseudofunctors are related. -/
instance {M : Type*} [Bicategory M] {F : M ⥤ᵖ C} {F' : M ⥤ᵖ D} [R.Functor F F'] [R.Tensor S S'] :
    R.Functor ((F.prod F).comp S.tensor) ((F'.prod F').comp S'.tensor) where
  obj a := inferInstanceAs (R.Obj (S.tensorObj (F.obj a.1) (F.obj a.2))
    (S'.tensorObj (F'.obj a.1) (F'.obj a.2)))
  map f := inferInstanceAs (R.Hom (S.tensorHom (F.map f.1) (F.map f.2))
    (S'.tensorHom (F'.map f.1) (F'.map f.2)))
  map₂ η := Tensor.cell (F.map₂ η.1) (F.map₂ η.2) (F'.map₂ η.1) (F'.map₂ η.2)
  mapId a := inferInstanceAs (R.Iso
    (S.tensorHomIso (F.mapId a.1) (F.mapId a.2) ≪≫ S.tensorIdIso (F.obj a.1) (F.obj a.2))
    (S'.tensorHomIso (F'.mapId a.1) (F'.mapId a.2) ≪≫ S'.tensorIdIso (F'.obj a.1) (F'.obj a.2)))
  mapComp f g := inferInstanceAs (R.Iso
    (S.tensorHomIso (F.mapComp f.1 g.1) (F.mapComp f.2 g.2) ≪≫
      (tensorator S.tensor (F.map f.1) (F.map g.1) (F.map f.2) (F.map g.2)).symm)
    (S'.tensorHomIso (F'.mapComp f.1 g.1) (F'.mapComp f.2 g.2) ≪≫
      (tensorator S'.tensor (F'.map f.1) (F'.map g.1) (F'.map f.2) (F'.map g.2)).symm))

/-- The units `U` and `U'` with their unitors are related. -/
class Unit (U : TensorUnit S) (U' : TensorUnit S') : Prop where
  unit : R.Obj U.unit U'.unit
  lApp (X : C) (X' : D) [R.Obj X X'] : R.Hom (U.lApp X) (U'.lApp X')
  lNat {X Y : C} (f : X ⟶ Y) {X' Y' : D} (f' : X' ⟶ Y') [R.Hom f f'] :
    R.Iso (U.lNat f) (U'.lNat f')
  rApp (X : C) (X' : D) [R.Obj X X'] : R.Hom (U.rApp X) (U'.rApp X')
  rNat {X Y : C} (f : X ⟶ Y) {X' Y' : D} (f' : X' ⟶ Y') [R.Hom f f'] :
    R.Iso (U.rNat f) (U'.rNat f')
  rInvApp (X : C) (X' : D) [R.Obj X X'] : R.Hom (U.rInvApp X) (U'.rInvApp X')
  rCounitIso (X : C) (X' : D) [R.Obj X X'] : R.Iso (U.rCounitIso X) (U'.rCounitIso X')

/-- The pentagonators `π` and `π'` are related. -/
class Pentagonator (π : Bicategory.Pentagonator S) (π' : Bicategory.Pentagonator S') : Prop where
  app (X Y Z W : C) (X' Y' Z' W' : D) [R.Obj X X'] [R.Obj Y Y'] [R.Obj Z Z'] [R.Obj W W'] :
    R.Iso (π.app X Y Z W) (π'.app X' Y' Z' W')

/-- The middle 2-unitors of `ν` and `ν'` are related. -/
class TwoUnitors {U : TensorUnit S} {U' : TensorUnit S'} (ν : Bicategory.TwoUnitors U)
    (ν' : Bicategory.TwoUnitors U') : Prop where
  middleApp (X Y : C) (X' Y' : D) [R.Obj X X'] [R.Obj Y Y'] :
    R.Iso (ν.middleApp X Y) (ν'.middleApp X' Y')

variable {π : Bicategory.Pentagonator S} {π' : Bicategory.Pentagonator S'} {hπ : π.Associahedron}
  {hπ' : π'.Associahedron} {U : TensorUnit S} {U' : TensorUnit S'} {ν : Bicategory.TwoUnitors U}
  {ν' : Bicategory.TwoUnitors U'}

/-- The braidings and hexagonators of `Br` and `Br'` are related. -/
class Braided (Br : BraidedMonoidalBicategory S π hπ U ν)
    (Br' : BraidedMonoidalBicategory S' π' hπ' U' ν') : Prop where
  bApp (X Y : C) (X' Y' : D) [R.Obj X X'] [R.Obj Y Y'] :
    R.Hom (Br.braiding.bApp X Y) (Br'.braiding.bApp X' Y')
  bNat {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) {X₁' X₂' Y₁' Y₂' : D} (f' : X₁' ⟶ X₂')
    (g' : Y₁' ⟶ Y₂') [R.Hom f f'] [R.Hom g g'] :
    R.Iso (Br.braiding.bNat f g) (Br'.braiding.bNat f' g')
  hexR (X Y Z : C) (X' Y' Z' : D) [R.Obj X X'] [R.Obj Y Y'] [R.Obj Z Z'] :
    R.Iso (Br.hexagonators.hexR X Y Z) (Br'.hexagonators.hexR X' Y' Z')
  hexS (X Y Z : C) (X' Y' Z' : D) [R.Obj X X'] [R.Obj Y Y'] [R.Obj Z Z'] :
    R.Iso (Br.hexagonators.hexS X Y Z) (Br'.hexagonators.hexS X' Y' Z')

/-- The full twists `b, b ≅ 1` of the syllepses `σ` and `σ'` are related. -/
class Syllepsis {β : Braiding S} {β' : Braiding S'} (σ : Bicategory.Syllepsis β)
    (σ' : Bicategory.Syllepsis β') : Prop where
  fullTwistIso (X Y : C) (X' Y' : D) [R.Obj X X'] [R.Obj Y Y'] :
    R.Iso (σ.fullTwistIso X Y) (σ'.fullTwistIso X' Y')

end FurtherTheorems.CellRelation
