/-
Trivialised double half-braidings over one another along a monoidal homomorphism.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.PullHom
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.PushHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.CentralizesImage
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.TrivialisedTensor

/-!
# Trivialised double half-braidings of images

Along a monoidal homomorphism that is an equivalence on 1-morphisms, the trivialisations of the
double half-braiding of two images correspond to those of the double half-braiding of the objects
they are images of. So do the central ones, and they commute with the same 1-morphisms, are pasted
from the same factors and multiply along the same products.

## Main definitions

* `FurtherProofs.EmergentFermions.IsTrivialisationOver`

## Main results

* `FurtherProofs.EmergentFermions.IsTrivialisationOver.isCentralTrivialisation_iff`
* `FurtherProofs.EmergentFermions.IsTrivialisationOver.squareComm_doubleSquare_iff`,
  `FurtherProofs.EmergentFermions.IsTrivialisationOver.squareComm_squareAfter_iff`
* `FurtherProofs.EmergentFermions.isTensorTrivialisation_iff`,
  `FurtherProofs.EmergentFermions.multiply_iff`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.OverCell

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F : A ⥤ᵖ D} [∀ a b : A, (F.mapFunctor a b).IsEquivalence] {p q p' q' : D} {P Q P' Q' : A}
  {e : p ⟶ F.obj P} {f : q ⟶ F.obj Q} {e' : p' ⟶ F.obj P'} {f' : q' ⟶ F.obj Q'}
  {x : p ⟶ q} {X : P ⟶ Q} {nx : x ≫ f ≅ e ≫ F.map X}
  {x' : p' ⟶ q'} {X' : P' ⟶ Q'} {nx' : x' ≫ f' ≅ e' ≫ F.map X'}
  {u : p ⟶ p'} {U : P ⟶ P'} {nu : u ≫ e' ≅ e ≫ F.map U}
  {v : q ⟶ q'} {V : Q ⟶ Q'} {nv : v ≫ f' ≅ f ≫ F.map V}

/-- 2-cells commute with squares iff those under them do. -/
theorem squareComm_iff (he : Bicategory.IsEquivalence e) (hf' : Bicategory.IsEquivalence f')
    {x₂ : p ⟶ q} {X₂ : P ⟶ Q} {nx₂ : x₂ ≫ f ≅ e ≫ F.map X₂}
    {x₂' : p' ⟶ q'} {X₂' : P' ⟶ Q'} {nx₂' : x₂' ≫ f' ≅ e' ≫ F.map X₂'}
    {n : u ≫ x' ≅ x ≫ v} {N : U ≫ X' ≅ X ≫ V} {m : u ≫ x₂' ≅ x₂ ≫ v}
    {M : U ≫ X₂' ≅ X₂ ≫ V} {s : x ⟶ x₂} {S : X ⟶ X₂} {t : x' ⟶ x₂'} {T : X' ⟶ X₂'}
    (h : F.OverCell (F.compOver nu nx') (F.compOver nx nv) n.hom N.hom)
    (h₂ : F.OverCell (F.compOver nu nx₂') (F.compOver nx₂ nv) m.hom M.hom)
    (hs : F.OverCell nx nx₂ s S) (ht : F.OverCell nx' nx₂' t T) :
    SquareComm n m s t ↔ SquareComm N M S T :=
  ⟨squareComm he h h₂ hs ht,
    unique_under hf' ((ht.whiskerLeft nu).comp h₂) (h.comp (hs.whiskerRight nv))⟩

end CategoryTheory.Pseudofunctor.OverCell

namespace FurtherProofs.EmergentFermions

section Factors

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H : MonoidalHomomorphismData U U'} {p q r : M'} {x y z : M} {e : p ⟶ H.obj x} {i : q ⟶ H.obj y}
  {j : r ⟶ H.obj z}
  {P : S'.tensorObj (S'.tensorObj p q) r ⟶ S'.tensorObj r (S'.tensorObj p q)}
  {P' : S'.tensorObj r (S'.tensorObj p q) ⟶ S'.tensorObj (S'.tensorObj p q) r}
  {bP : S.tensorObj (S.tensorObj x y) z ⟶ S.tensorObj z (S.tensorObj x y)}
  {bP' : S.tensorObj z (S.tensorObj x y) ⟶ S.tensorObj (S.tensorObj x y) z}
  (nP : P ≫ H.tensorEnd j (H.tensorEnd e i) ≅ H.tensorEnd (H.tensorEnd e i) j ≫ H.map bP)
  (nP' : P' ≫ H.tensorEnd (H.tensorEnd e i) j ≅ H.tensorEnd j (H.tensorEnd e i) ≫ H.map bP')

/-- The trivialisation at once lies over one, at any ends. -/
theorem overCell_firstTensorCell {T : P ≫ P' ≅ 𝟙 _} {τP : bP ≫ bP' ≅ 𝟙 _}
    (h : H.toPseudofunctor.OverCell (H.toPseudofunctor.compOver nP nP')
      (H.toPseudofunctor.idOver (H.tensorEnd (H.tensorEnd e i) j)) T.hom τP.hom) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (ωInvSquareAt e i j)
        (H.toPseudofunctor.compOver (H.toPseudofunctor.compOver nP nP') (H.ωSquareAt e i j)))
      (H.toPseudofunctor.idOver (H.tensorEnd e (H.tensorEnd i j)))
      (firstTensorCell S' _ _ _ T) (firstTensorCell S x y z τP) :=
  Pseudofunctor.OverCell.bicategoricalComp (Pseudofunctor.OverCell.refl _) <|
    Pseudofunctor.OverCell.bicategoricalComp ((h.whiskerRight _).whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalComp overCell_assocCounit <|
    Pseudofunctor.OverCell.refl _

variable {bxz : S.tensorObj x z ⟶ S.tensorObj z x} {bzx : S.tensorObj z x ⟶ S.tensorObj x z}
  {hxz : S'.tensorObj p r ⟶ S'.tensorObj r p} {hzx : S'.tensorObj r p ⟶ S'.tensorObj p r}
  {nxz : hxz ≫ H.tensorEnd j e ≅ H.tensorEnd e j ≫ H.map bxz}
  {nzx : hzx ≫ H.tensorEnd e j ≅ H.tensorEnd j e ≫ H.map bzx}
  {tx : hxz ≫ hzx ≅ 𝟙 _} {τx : bxz ≫ bzx ≅ 𝟙 _}
  {byz : S.tensorObj y z ⟶ S.tensorObj z y} {bzy : S.tensorObj z y ⟶ S.tensorObj y z}
  {hyz : S'.tensorObj q r ⟶ S'.tensorObj r q} {hzy : S'.tensorObj r q ⟶ S'.tensorObj q r}
  {nyz : hyz ≫ H.tensorEnd j i ≅ H.tensorEnd i j ≫ H.map byz}
  {nzy : hzy ≫ H.tensorEnd i j ≅ H.tensorEnd j i ≫ H.map bzy}
  {ty : hyz ≫ hzy ≅ 𝟙 _} {τy : byz ≫ bzy ≅ 𝟙 _}

/-- The trivialisation factor by factor lies over one, at any ends. -/
theorem overCell_firstFactorsCell
    {V : S'.assocInvApp p q r ≫ P ≫ S'.assocInvApp r p q ≅
      S'.tensorHom (𝟙 p) hyz ≫ S'.assocInvApp p r q ≫ S'.tensorHom hxz (𝟙 q)}
    {bV : S.assocInvApp x y z ≫ bP ≫ S.assocInvApp z x y ≅
      S.tensorHom (𝟙 x) byz ≫ S.assocInvApp x z y ≫ S.tensorHom bxz (𝟙 y)}
    {R : S'.assocApp r p q ≫ P' ≫ S'.assocApp p q r ≅
      S'.tensorHom hzx (𝟙 q) ≫ S'.assocApp p r q ≫ S'.tensorHom (𝟙 p) hzy}
    {bR : S.assocApp z x y ≫ bP' ≫ S.assocApp x y z ≅
      S.tensorHom bzx (𝟙 y) ≫ S.assocApp x z y ≫ S.tensorHom (𝟙 x) bzy}
    (hV : H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (ωInvSquareAt e i j)
        (H.toPseudofunctor.compOver nP (ωInvSquareAt j e i)))
      (H.toPseudofunctor.compOver (H.tensorSquare (H.toPseudofunctor.idOver e) nyz)
        (H.toPseudofunctor.compOver (ωInvSquareAt e j i)
          (H.tensorSquare nxz (H.toPseudofunctor.idOver i)))) V.hom bV.hom)
    (hR : H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.ωSquareAt j e i)
        (H.toPseudofunctor.compOver nP' (H.ωSquareAt e i j)))
      (H.toPseudofunctor.compOver (H.tensorSquare nzx (H.toPseudofunctor.idOver i))
        (H.toPseudofunctor.compOver (H.ωSquareAt e j i)
          (H.tensorSquare (H.toPseudofunctor.idOver e) nzy))) R.hom bR.hom)
    (hx : H.toPseudofunctor.OverCell (H.toPseudofunctor.compOver nxz nzx)
      (H.toPseudofunctor.idOver (H.tensorEnd e j)) tx.hom τx.hom)
    (hy : H.toPseudofunctor.OverCell (H.toPseudofunctor.compOver nyz nzy)
      (H.toPseudofunctor.idOver (H.tensorEnd i j)) ty.hom τy.hom) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (ωInvSquareAt e i j)
        (H.toPseudofunctor.compOver (H.toPseudofunctor.compOver nP nP') (H.ωSquareAt e i j)))
      (H.toPseudofunctor.idOver (H.tensorEnd e (H.tensorEnd i j)))
      (firstFactorsCell V R tx ty) (firstFactorsCell bV bR τx τy) :=
  Pseudofunctor.OverCell.bicategoricalComp (Pseudofunctor.OverCell.refl _) <|
    Pseudofunctor.OverCell.bicategoricalComp
      ((overCell_assocCounit.inv.whiskerRight _).whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalComp (hV.whiskerRight _) <|
    Pseudofunctor.OverCell.bicategoricalComp (hR.whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalComp ((((overCell_rightComp nxz nzx i).inv.comp
      ((overCell_rightMap₂ hx i).comp overCell_tensorIdIso)).whiskerRight _).whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalComp
      ((overCell_assocCounit.whiskerRight _).whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalComp ((overCell_leftComp nyz nzy e).inv.comp
      ((overCell_leftMap₂ hy e).comp overCell_tensorIdIso)) <|
    Pseudofunctor.OverCell.refl _

end Factors

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {MB : MonoidalBicategory B}
  {B' : Type u₂} [Bicategory.{w₂, v₂} B'] {MB' : MonoidalBicategory B'}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}
  {X Y X₁ Y₁ : HalfBraided MB} {X' Y' X₁' Y₁' : HalfBraided MB'}
  {e : X'.obj ⟶ H.obj X.obj} {i : Y'.obj ⟶ H.obj Y.obj}
  {e₁ : X₁'.obj ⟶ H.obj X₁.obj} {i₁ : Y₁'.obj ⟶ H.obj Y₁.obj}

/-- A trivialised double half-braiding of images of half-braided objects **lies over** one of the
objects. -/
def IsTrivialisationOver (sX : BraidSquares H e X.braiding.app X'.braiding.app)
    (sY : BraidSquares H i Y.braiding.app Y'.braiding.app)
    (t' : X'.braiding.app Y'.obj ≫ Y'.braiding.app X'.obj ≅ 𝟙 _)
    (t : X.braiding.app Y.obj ≫ Y.braiding.app X.obj ≅ 𝟙 _) : Prop :=
  H.toPseudofunctor.OverCell (H.toPseudofunctor.compOver (sX i) (sY e))
    (H.toPseudofunctor.idOver (H.tensorEnd e i)) t'.hom t.hom

variable {sX : BraidSquares H e X.braiding.app X'.braiding.app}
  {sY : BraidSquares H i Y.braiding.app Y'.braiding.app}
  {sX₁ : BraidSquares H e₁ X₁.braiding.app X₁'.braiding.app}
  {sY₁ : BraidSquares H i₁ Y₁.braiding.app Y₁'.braiding.app}
  {t' : X'.braiding.app Y'.obj ≫ Y'.braiding.app X'.obj ≅ 𝟙 _}
  {t : X.braiding.app Y.obj ≫ Y.braiding.app X.obj ≅ 𝟙 _}

section Exists

variable (he : Bicategory.IsEquivalence e) (hi : Bicategory.IsEquivalence i)
  (sX : BraidSquares H e X.braiding.app X'.braiding.app)
  (sY : BraidSquares H i Y.braiding.app Y'.braiding.app)
include he hi

/-- There is a trivialisation over every one. -/
theorem exists_isTrivialisationOver (t : X.braiding.app Y.obj ≫ Y.braiding.app X.obj ≅ 𝟙 _) :
    ∃ t', IsTrivialisationOver sX sY t' t :=
  ⟨Pseudofunctor.under₂Iso (isEquivalence_tensorEnd he hi) _ _ t,
    Pseudofunctor.overCell_under₂ (isEquivalence_tensorEnd he hi) _ _ _⟩

/-- There is a trivialisation under every one. -/
theorem exists_isTrivialisationOver_of_image
    [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
    (t' : X'.braiding.app Y'.obj ≫ Y'.braiding.app X'.obj ≅ 𝟙 _) :
    ∃ t, IsTrivialisationOver sX sY t' t :=
  ⟨H.toPseudofunctor.reflect₂Iso (isEquivalence_tensorEnd he hi) _ _ t',
    H.toPseudofunctor.overCell_reflect₂ (isEquivalence_tensorEnd he hi) _ _ _⟩

end Exists

variable [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]

/-- Central trivialisations lie over central ones. -/
theorem IsTrivialisationOver.isCentralTrivialisation_iff
    (E : Pseudofunctor.Ends H.toPseudofunctor (Pseudofunctor.id B'))
    (h : IsTrivialisationOver sX sY t' t)
    (he : Bicategory.IsEquivalence e) (hi : Bicategory.IsEquivalence i)
    (nX : SquaresNatural sX X.braiding.squares X'.braiding.squares)
    (mX : SquaresMonoidal sX X.braiding.monoidality X'.braiding.monoidality)
    (nY : SquaresNatural sY Y.braiding.squares Y'.braiding.squares)
    (mY : SquaresMonoidal sY Y.braiding.monoidality Y'.braiding.monoidality) :
    IsCentralTrivialisation t' ↔ IsCentralTrivialisation t := by
  have h₁ := (cellsOver_braidingCell hi nX mX (sl := sY)
    fun _ _ _ hj => isEquivalence_tensorEnd hi hj).compCell
      (cellsOver_braidingCell he nY mY (sl := sX) fun _ _ _ hj => isEquivalence_tensorEnd he hj)
  have h₂ := cellsOver_idCell (tensorBraidSquares sX sY)
  exact ⟨cellCompatible_of_over (isEquivalence_tensorEnd he hi) h₁ h₂ h,
    cellCompatible_of_under E (isEquivalence_tensorEnd he hi) h₁ h₂ h⟩

/-- A 1-morphism between images commutes with trivialisations iff the one under it does. -/
theorem IsTrivialisationOver.squareComm_doubleSquare_iff {f : X ⟶ X₁} {f' : X' ⟶ X₁'}
    {n : TwoHalfBraiding.Hom.hom f' ≫ e₁ ≅ e ≫ H.map (TwoHalfBraiding.Hom.hom f)}
    (hf : CellsOver sX sX₁ n (TwoHalfBraiding.Hom.cell f) (TwoHalfBraiding.Hom.cell f'))
    {u' : X₁'.braiding.app Y'.obj ≫ Y'.braiding.app X₁'.obj ≅ 𝟙 _}
    {u : X₁.braiding.app Y.obj ≫ Y.braiding.app X₁.obj ≅ 𝟙 _}
    (h : IsTrivialisationOver sX sY t' t) (h₁ : IsTrivialisationOver sX₁ sY u' u)
    (he : Bicategory.IsEquivalence e) (he₁ : Bicategory.IsEquivalence e₁)
    (hi : Bicategory.IsEquivalence i)
    (nY : SquaresNatural sY Y.braiding.squares Y'.braiding.squares) :
    SquareComm (doubleSquare f' Y') (idNat _) t'.hom u'.hom ↔
      SquareComm (doubleSquare f Y) (idNat _) t.hom u.hom :=
  Pseudofunctor.OverCell.squareComm_iff (isEquivalence_tensorEnd he hi)
    (isEquivalence_tensorEnd he₁ hi) (Pseudofunctor.OverCell.pasteNat (hf i hi) (nY e e₁ he n))
    (Pseudofunctor.OverCell.idNat _) h h₁

/-- A 1-morphism between images commutes with trivialisations at them iff the one under it does. -/
theorem IsTrivialisationOver.squareComm_squareAfter_iff {g : Y ⟶ Y₁} {g' : Y' ⟶ Y₁'}
    {n : TwoHalfBraiding.Hom.hom g' ≫ i₁ ≅ i ≫ H.map (TwoHalfBraiding.Hom.hom g)}
    (hg : CellsOver sY sY₁ n (TwoHalfBraiding.Hom.cell g) (TwoHalfBraiding.Hom.cell g'))
    {u' : X'.braiding.app Y₁'.obj ≫ Y₁'.braiding.app X'.obj ≅ 𝟙 _}
    {u : X.braiding.app Y₁.obj ≫ Y₁.braiding.app X.obj ≅ 𝟙 _}
    (h : IsTrivialisationOver sX sY t' t) (h₁ : IsTrivialisationOver sX sY₁ u' u)
    (he : Bicategory.IsEquivalence e) (hi : Bicategory.IsEquivalence i)
    (hi₁ : Bicategory.IsEquivalence i₁)
    (nX : SquaresNatural sX X.braiding.squares X'.braiding.squares) :
    SquareComm (squareAfter X' g') (idNat _) t'.hom u'.hom ↔
      SquareComm (squareAfter X g) (idNat _) t.hom u.hom :=
  Pseudofunctor.OverCell.squareComm_iff (isEquivalence_tensorEnd he hi)
    (isEquivalence_tensorEnd he hi₁) (Pseudofunctor.OverCell.pasteNat (nX i i₁ hi n) (hg e he))
    (Pseudofunctor.OverCell.idNat _) h h₁

/-- Trivialisations are pasted iff those under them are. -/
theorem isTensorTrivialisation_iff {u' : X₁'.braiding.app Y'.obj ≫ Y'.braiding.app X₁'.obj ≅ 𝟙 _}
    {u : X₁.braiding.app Y.obj ≫ Y.braiding.app X₁.obj ≅ 𝟙 _}
    {T' : tensorFamily X'.braiding.app X₁'.braiding.app Y'.obj ≫
      Y'.braiding.app (MB'.tensorObj X'.obj X₁'.obj) ≅ 𝟙 _}
    {T : tensorFamily X.braiding.app X₁.braiding.app Y.obj ≫
      Y.braiding.app (MB.tensorObj X.obj X₁.obj) ≅ 𝟙 _}
    (h : IsTrivialisationOver sX sY t' t) (h₁ : IsTrivialisationOver sX₁ sY u' u)
    (hT : H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (tensorBraidSquares sX sX₁ i) (sY (H.tensorEnd e e₁)))
      (H.toPseudofunctor.idOver (H.tensorEnd (H.tensorEnd e e₁) i)) T'.hom T.hom)
    (he : Bicategory.IsEquivalence e) (he₁ : Bicategory.IsEquivalence e₁)
    (hi : Bicategory.IsEquivalence i)
    (mY : SquaresMonoidal sY Y.braiding.monoidality Y'.braiding.monoidality) :
    IsTensorTrivialisation (W := X') (W' := X₁') (Y := Y') t' u' T' ↔
      IsTensorTrivialisation (W := X) (W' := X₁) (Y := Y) t u T := by
  have hE := isEquivalence_tensorEnd he (isEquivalence_tensorEnd he₁ hi)
  have h₂ := overCell_firstTensorCell _ _ hT
  have h₃ := overCell_firstFactorsCell _ _ (overCell_hexagonCell (sq := sX) (sk := sX₁) i)
    (mY _ _ he he₁) h h₁
  exact ⟨Pseudofunctor.OverCell.unique hE h₂ h₃, Pseudofunctor.OverCell.unique_under hE h₂ h₃⟩

/-- Trivialisations multiply iff those under them do. -/
theorem multiply_iff {W : HalfBraided MB} {W' : HalfBraided MB'} {j : W'.obj ⟶ H.obj W.obj}
    {sW : BraidSquares H j W.braiding.app W'.braiding.app}
    {u' : X'.braiding.app Y₁'.obj ≫ Y₁'.braiding.app X'.obj ≅ 𝟙 _}
    {u : X.braiding.app Y₁.obj ≫ Y₁.braiding.app X.obj ≅ 𝟙 _}
    {r' : X'.braiding.app W'.obj ≫ W'.braiding.app X'.obj ≅ 𝟙 _}
    {r : X.braiding.app W.obj ≫ W.braiding.app X.obj ≅ 𝟙 _}
    {m' : MB'.tensorObj Y'.obj Y₁'.obj ⟶ W'.obj} {m : MB.tensorObj Y.obj Y₁.obj ⟶ W.obj}
    {n : m' ≫ j ≅ H.tensorEnd i i₁ ≫ H.map m}
    {c' : MB'.tensorHom m' (𝟙 X'.obj) ≫ W'.braiding.app X'.obj ≅
      tensorFamily Y'.braiding.app Y₁'.braiding.app X'.obj ≫ MB'.tensorHom (𝟙 X'.obj) m'}
    {c : MB.tensorHom m (𝟙 X.obj) ≫ W.braiding.app X.obj ≅
      tensorFamily Y.braiding.app Y₁.braiding.app X.obj ≫ MB.tensorHom (𝟙 X.obj) m}
    (hc : H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare n (H.toPseudofunctor.idOver e)) (sW e))
      (H.toPseudofunctor.compOver (tensorBraidSquares sY sY₁ e)
        (H.tensorSquare (H.toPseudofunctor.idOver e) n)) c'.hom c.hom)
    (h : IsTrivialisationOver sX sY t' t) (h₁ : IsTrivialisationOver sX sY₁ u' u)
    (h₂ : IsTrivialisationOver sX sW r' r)
    (he : Bicategory.IsEquivalence e) (hi : Bicategory.IsEquivalence i)
    (hi₁ : Bicategory.IsEquivalence i₁) (hj : Bicategory.IsEquivalence j)
    (nX : SquaresNatural sX X.braiding.squares X'.braiding.squares)
    (mX : SquaresMonoidal sX X.braiding.monoidality X'.braiding.monoidality) :
    Multiply c' t' u' r' ↔ Multiply c t u r := by
  have hii := isEquivalence_tensorEnd hi hi₁
  have hE := isEquivalence_tensorEnd he hii
  have hE' := isEquivalence_tensorEnd (isEquivalence_tensorEnd he hi) hi₁
  have key {T' : X'.braiding.app (MB'.tensorObj Y'.obj Y₁'.obj) ≫
        tensorFamily Y'.braiding.app Y₁'.braiding.app X'.obj ≅ 𝟙 _}
      {T : X.braiding.app (MB.tensorObj Y.obj Y₁.obj) ≫
        tensorFamily Y.braiding.app Y₁.braiding.app X.obj ≅ 𝟙 _}
      (hT : H.toPseudofunctor.OverCell
        (H.toPseudofunctor.compOver (sX (H.tensorEnd i i₁)) (tensorBraidSquares sY sY₁ e))
        (H.toPseudofunctor.idOver (H.tensorEnd e (H.tensorEnd i i₁))) T'.hom T.hom) :
      (SquareComm (pasteNat (X'.braiding.squares m') c') (idNat _) T'.hom r'.hom ∧
        Descent.tensorCell MB'.toTensorAssociator X'.obj Y'.obj Y₁'.obj T' =
          Descent.factorsCell (X'.braiding.monoidality Y'.obj Y₁'.obj)
            (hexagonCell Y'.braiding.app Y₁'.braiding.app X'.obj) t' u') ↔
      (SquareComm (pasteNat (X.braiding.squares m) c) (idNat _) T.hom r.hom ∧
        Descent.tensorCell MB.toTensorAssociator X.obj Y.obj Y₁.obj T =
          Descent.factorsCell (X.braiding.monoidality Y.obj Y₁.obj)
            (hexagonCell Y.braiding.app Y₁.braiding.app X.obj) t u) := by
    refine and_congr (Pseudofunctor.OverCell.squareComm_iff hE (isEquivalence_tensorEnd he hj)
      (Pseudofunctor.OverCell.pasteNat (nX _ _ hii n) hc) (Pseudofunctor.OverCell.idNat _) hT h₂) ?_
    have h₃ := overCell_tensorCellAt _ _ hT
    have h₄ := overCell_factorsCellAt _ _ (mX _ _ hi hi₁) (overCell_hexagonCell e) h h₁
    exact ⟨Pseudofunctor.OverCell.unique hE' h₃ h₄, Pseudofunctor.OverCell.unique_under hE' h₃ h₄⟩
  constructor
  · rintro ⟨T', hT'⟩
    exact ⟨_, (key (T := H.toPseudofunctor.reflect₂Iso hE _ _ T')
      (H.toPseudofunctor.overCell_reflect₂ hE _ _ _)).1 hT'⟩
  · rintro ⟨T, hT⟩
    exact ⟨_, (key (T' := Pseudofunctor.under₂Iso hE _ _ T)
      (Pseudofunctor.overCell_under₂ hE _ _ _)).2 hT⟩

end FurtherProofs.EmergentFermions
