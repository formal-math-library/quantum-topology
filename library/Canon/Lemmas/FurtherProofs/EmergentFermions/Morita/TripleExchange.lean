/-
The exchange of a module 2-functor with three half-braided endofunctors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.IdentityReadings
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.Pass
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TripleBraiding

/-!
# The exchange with three half-braided endofunctors

The half-braiding of `Z` is natural at that of `Y` with `X`, and it splits at the composite of `X`
and `Y`. A module 2-functor `T` over the endofunctors is exchanged with each of these passings, and
the pasted squares lie over one another.

* `FurtherProofs.EmergentFermions.exchangedBoth`: passing two endofunctors at once, exchanged.
* `FurtherProofs.EmergentFermions.overCell_exchangedTriple`: passing `X`, then the composite of
  `X` and `Y`, corresponds to passing one after the other.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Pseudofunctor (OverCell)
open HigherFusion.LinearModuleEnd (cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {E : Type u₁} [Bicategory.{w₁, v₁} E] {F : D ⥤ᵖ E}
  {z w w' x : E} {X Y Y' Z : D}

/-- Composites of two squares lie over one another if those of conjugate squares do. -/
theorem overCell_compOver_of_squareComm {e e₂ : z ⟶ F.obj X} {e' e₂' : w ⟶ F.obj Y}
    {f f₂ : w' ⟶ F.obj Y'} {e'' e₂'' : x ⟶ F.obj Z} {u : z ⟶ w} {p : X ⟶ Y} {v : w ⟶ x} {q : Y ⟶ Z}
    {u' : z ⟶ w'} {p' : X ⟶ Y'} {v' : w' ⟶ x} {q' : Y' ⟶ Z} {n : u ≫ e' ≅ e ≫ F.map p}
    {m : v ≫ e'' ≅ e' ≫ F.map q} {n' : u' ≫ f ≅ e ≫ F.map p'} {m' : v' ≫ e'' ≅ f ≫ F.map q'}
    {N : u ≫ e₂' ≅ e₂ ≫ F.map p} {M : v ≫ e₂'' ≅ e₂' ≫ F.map q} {N' : u' ≫ f₂ ≅ e₂ ≫ F.map p'}
    {M' : v' ≫ e₂'' ≅ f₂ ≫ F.map q'} {t : u ≫ v ⟶ u' ≫ v'} {s : p ≫ q ⟶ p' ≫ q'}
    (H : F.OverCell (F.compOver n m) (F.compOver n' m') t s) {L : e ≅ e₂} {R : e'' ≅ e₂''}
    {K : e' ≅ e₂'} {K' : f ≅ f₂} (hn : SquareComm n N L.hom K.hom) (hm : SquareComm m M K.hom R.hom)
    (hn' : SquareComm n' N' L.hom K'.hom) (hm' : SquareComm m' M' K'.hom R.hom) :
    F.OverCell (F.compOver N M) (F.compOver N' M') t s :=
  ((readsOver_iff_squareComm.2 hn).compOver (readsOver_iff_squareComm.2 hm)).overCell
    ((readsOver_iff_squareComm.2 hn').compOver (readsOver_iff_squareComm.2 hm')) H
    (core_reads_self _) (core_reads_self _)

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (X Y Z : HalfBraided (LinearModuleEnd.monoidal k A))
  (T : ModuleTwoFunctor (evalModule k A) (evalModule k A)) (m : M)

/-- The exchange with the half-braiding of `Y` with `X`, before `Z`. -/
theorem squareComm_exchangeRight : SquareComm (exchangeRight T (Y.braiding.app X.obj) Z.obj m)
    (exchangedRight T (Y.braiding.app X.obj) Z.obj m) (exchangeSplitLeft T X.obj Y.obj Z.obj m).hom
    (exchangeSplitLeft T Y.obj X.obj Z.obj m).hom :=
  (readsOver_iff_squareComm (F := T.toPseudofunctor)).1
    ((readsOver_exchangedRight T (Y.braiding.app X.obj) Z.obj m).congr_sides
      (F := T.toPseudofunctor) (overCell_exchangeRight T (Y.braiding.app X.obj) Z.obj m)
      (s := Iso.refl _) (s' := Iso.refl _) (OverCell.refl _) rfl rfl)

/-- The exchange with the half-braiding of `Y` with `X`, after `Z`. -/
theorem squareComm_exchangeLeft : SquareComm (exchangeLeft T Z.obj (Y.braiding.app X.obj) m)
    (exchangeImage T Z.obj (passedSquare Y T X.obj m))
    (exchangeSplitRight T Z.obj X.obj Y.obj m).hom (exchangeSplitRight T Z.obj Y.obj X.obj m).hom :=
  (exchangeSplit_left T Z.obj (Y.braiding.app X.obj) m).comp
    ((SquareComm.map Z.obj.1.toPseudofunctor (conjSquare_squareComm
      (exchangeSquare T (Y.braiding.app X.obj) m) (exchangeSplit T X.obj Y.obj m)
      (exchangeSplit T Y.obj X.obj m))).whiskerRight (exchangeNat T Z.obj _))

/-- The exchanged square of passing two endofunctors at once. -/
def exchangedBoth (G H : LinearModuleEnd k A) :=
  Bicategory.conjSquare (exchangeSquare T
      (Z.braiding.app ((OppEnd.monoidal k A).tensorObj G H)) m)
    (exchangeSplitLeft T G H Z.obj m) (exchangeSplitRight T Z.obj G H m)

/-- It is the exchanged square of passing the composite, with its ends split. -/
theorem conjSquare_passedSquare (G H : LinearModuleEnd k A) :
    Bicategory.conjSquare (passedSquare Z T ((OppEnd.monoidal k A).tensorObj G H) m)
      (whiskerLeftIso (G.1.map (H.1.map (T.χApp Z.obj m)))
          (exchangeSplit T G H (Z.obj.1.obj m)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (G.1.mapComp _ _).symm _)
      (whiskerRightIso (Z.obj.1.map₂Iso (exchangeSplit T G H m)) _) = exchangedBoth Z T m G H :=
  CategoryTheory.Bicategory.conjSquare_trans (D := M) _ _ _ _ _

/-- The exchanged squares lie over the naturality of the half-braiding of `Z`. -/
theorem overCell_exchangedBoth : T.toPseudofunctor.OverCell
    (T.toPseudofunctor.compOver (exchangedRight T (Y.braiding.app X.obj) Z.obj m)
      (exchangedBoth Z T m Y.obj X.obj))
    (T.toPseudofunctor.compOver (exchangedBoth Z T m X.obj Y.obj)
      (exchangeImage T Z.obj (passedSquare Y T X.obj m)))
    (sharpSquare Z (Y.braiding.app X.obj) (T.obj m)).hom
    (sharpSquare Z (Y.braiding.app X.obj) m).hom :=
  overCell_compOver_of_squareComm (D := M) (E := M) (F := T.toPseudofunctor)
    (overCell_sharpSquare Z T (Y.braiding.app X.obj) m) (squareComm_exchangeRight X Y Z T m)
    (conjSquare_squareComm _ _ _) (conjSquare_squareComm _ _ _) (squareComm_exchangeLeft X Y Z T m)

/-- The exchanged squares lie over the splitting of the half-braiding of `Z`. -/
theorem overCell_exchangedSplit (G H : LinearModuleEnd k A) :
    T.toPseudofunctor.OverCell (exchangedBoth Z T m G H)
      (T.toPseudofunctor.compOver (exchangeImage T G (passedSquare Z T H m))
        (exchangedRight T (Z.braiding.app G) H m))
      (sharpSplit Z H G (T.obj m)).hom (sharpSplit Z H G m).hom :=
  conjSquare_passedSquare Z T m G H ▸ (overCell_splitPass_iff T _ _ _
    (cellIso k A (Z.braiding.monoidality H G) _) (cellIso k A (Z.braiding.monoidality H G) _)).1
      (exchangeSquare_map₂ T (Z.braiding.monoidality H G).hom m)

/-- **The exchange with three half-braided endofunctors.** -/
theorem overCell_exchangedTriple : T.toPseudofunctor.OverCell
    (T.toPseudofunctor.compOver (exchangedRight T (Y.braiding.app X.obj) Z.obj m)
      (exchangedBoth Z T m Y.obj X.obj))
    (T.toPseudofunctor.compOver (exchangeImage T X.obj (passedSquare Z T Y.obj m))
      (T.toPseudofunctor.compOver (exchangedRight T (Z.braiding.app X.obj) Y.obj m)
        (exchangeImage T Z.obj (passedSquare Y T X.obj m))))
    (sharpTripleApp X Y Z (T.obj m)).hom (sharpTripleApp X Y Z m).hom :=
  OverCell.comp (F := T.toPseudofunctor) (overCell_exchangedBoth X Y Z T m)
    (OverCell.comp (F := T.toPseudofunctor)
      ((overCell_exchangedSplit Z T m X.obj Y.obj).whiskerRight (F := T.toPseudofunctor) _)
      (OverCell.associator_hom (F := T.toPseudofunctor) _ _ _))

end FurtherProofs.EmergentFermions

end
