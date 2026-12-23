/-
Images of half-braided objects that centralize a central homomorphism.
-/
import Canon.Lemmas.Bicategory.OverUnder
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.OverTensorFamily
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.BraidingOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.Centralizes
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Image

/-!
# Images of objects that centralize

Let `H : Z ⟶ C` and `K : Z ⟶ D` be central homomorphisms and `Φ : C ⟶ D` a monoidal homomorphism
under `Z` along which the half-braidings of the images of `K` lie over those of `H`. Then the image
under `Φ` of a half-braided object that centralizes `H` centralizes `K`.

## Main results

* `FurtherProofs.EmergentFermions.overCell_tensorCellAt`,
  `FurtherProofs.EmergentFermions.overCell_factorsCellAt`: trivialised double braidings with a
  tensor product over one another.
* `FurtherProofs.EmergentFermions.Centralizes.image`
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

section Factors

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H : MonoidalHomomorphismData U U'} {p q r : M'} {x y z : M} {e : p ⟶ H.obj x} {i : q ⟶ H.obj y}
  {j : r ⟶ H.obj z}
  {P : S'.tensorObj p (S'.tensorObj q r) ⟶ S'.tensorObj (S'.tensorObj q r) p}
  {P' : S'.tensorObj (S'.tensorObj q r) p ⟶ S'.tensorObj p (S'.tensorObj q r)}
  {bP : S.tensorObj x (S.tensorObj y z) ⟶ S.tensorObj (S.tensorObj y z) x}
  {bP' : S.tensorObj (S.tensorObj y z) x ⟶ S.tensorObj x (S.tensorObj y z)}
  (nP : P ≫ H.tensorEnd (H.tensorEnd i j) e ≅ H.tensorEnd e (H.tensorEnd i j) ≫ H.map bP)
  (nP' : P' ≫ H.tensorEnd e (H.tensorEnd i j) ≅ H.tensorEnd (H.tensorEnd i j) e ≫ H.map bP')

/-- The trivialisation at once lies over one, at any ends. -/
theorem overCell_tensorCellAt {T : P ≫ P' ≅ 𝟙 _} {τP : bP ≫ bP' ≅ 𝟙 _}
    (h : H.toPseudofunctor.OverCell (H.toPseudofunctor.compOver nP nP')
      (H.toPseudofunctor.idOver (H.tensorEnd e (H.tensorEnd i j))) T.hom τP.hom) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.ωSquareAt e i j)
        (H.toPseudofunctor.compOver (H.toPseudofunctor.compOver nP nP') (ωInvSquareAt e i j)))
      (H.toPseudofunctor.idOver (H.tensorEnd (H.tensorEnd e i) j))
      (Descent.tensorCell S' _ _ _ T) (Descent.tensorCell S x y z τP) :=
  Pseudofunctor.OverCell.bicategoricalComp (Pseudofunctor.OverCell.refl _) <|
    Pseudofunctor.OverCell.bicategoricalComp ((h.whiskerRight _).whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalComp overCell_assocUnit.inv <|
    Pseudofunctor.OverCell.refl _

variable {bxy : S.tensorObj x y ⟶ S.tensorObj y x} {byx : S.tensorObj y x ⟶ S.tensorObj x y}
  {hxy : S'.tensorObj p q ⟶ S'.tensorObj q p} {hyx : S'.tensorObj q p ⟶ S'.tensorObj p q}
  {nxy : hxy ≫ H.tensorEnd i e ≅ H.tensorEnd e i ≫ H.map bxy}
  {nyx : hyx ≫ H.tensorEnd e i ≅ H.tensorEnd i e ≫ H.map byx}
  {ty : hxy ≫ hyx ≅ 𝟙 _} {τy : bxy ≫ byx ≅ 𝟙 _}
  {bxz : S.tensorObj x z ⟶ S.tensorObj z x} {bzx : S.tensorObj z x ⟶ S.tensorObj x z}
  {hxz : S'.tensorObj p r ⟶ S'.tensorObj r p} {hzx : S'.tensorObj r p ⟶ S'.tensorObj p r}
  {nxz : hxz ≫ H.tensorEnd j e ≅ H.tensorEnd e j ≫ H.map bxz}
  {nzx : hzx ≫ H.tensorEnd e j ≅ H.tensorEnd j e ≫ H.map bzx}
  {tz : hxz ≫ hzx ≅ 𝟙 _} {τz : bxz ≫ bzx ≅ 𝟙 _}

/-- The trivialisation factor by factor lies over one, at any ends. -/
theorem overCell_factorsCellAt
    {R : S'.assocApp p q r ≫ P ≫ S'.assocApp q r p ≅
      S'.tensorHom hxy (𝟙 r) ≫ S'.assocApp q p r ≫ S'.tensorHom (𝟙 q) hxz}
    {bR : S.assocApp x y z ≫ bP ≫ S.assocApp y z x ≅
      S.tensorHom bxy (𝟙 z) ≫ S.assocApp y x z ≫ S.tensorHom (𝟙 y) bxz}
    {Q : S'.assocInvApp q r p ≫ P' ≫ S'.assocInvApp p q r ≅
      S'.tensorHom (𝟙 q) hzx ≫ S'.assocInvApp q p r ≫ S'.tensorHom hyx (𝟙 r)}
    {bQ : S.assocInvApp y z x ≫ bP' ≫ S.assocInvApp x y z ≅
      S.tensorHom (𝟙 y) bzx ≫ S.assocInvApp y x z ≫ S.tensorHom byx (𝟙 z)}
    (hR : H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.ωSquareAt e i j)
        (H.toPseudofunctor.compOver nP (H.ωSquareAt i j e)))
      (H.toPseudofunctor.compOver (H.tensorSquare nxy (H.toPseudofunctor.idOver j))
        (H.toPseudofunctor.compOver (H.ωSquareAt i e j)
          (H.tensorSquare (H.toPseudofunctor.idOver i) nxz))) R.hom bR.hom)
    (hQ : H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (ωInvSquareAt i j e)
        (H.toPseudofunctor.compOver nP' (ωInvSquareAt e i j)))
      (H.toPseudofunctor.compOver (H.tensorSquare (H.toPseudofunctor.idOver i) nzx)
        (H.toPseudofunctor.compOver (ωInvSquareAt i e j)
          (H.tensorSquare nyx (H.toPseudofunctor.idOver j)))) Q.hom bQ.hom)
    (hy : H.toPseudofunctor.OverCell (H.toPseudofunctor.compOver nxy nyx)
      (H.toPseudofunctor.idOver (H.tensorEnd e i)) ty.hom τy.hom)
    (hz : H.toPseudofunctor.OverCell (H.toPseudofunctor.compOver nxz nzx)
      (H.toPseudofunctor.idOver (H.tensorEnd e j)) tz.hom τz.hom) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.ωSquareAt e i j)
        (H.toPseudofunctor.compOver (H.toPseudofunctor.compOver nP nP') (ωInvSquareAt e i j)))
      (H.toPseudofunctor.idOver (H.tensorEnd (H.tensorEnd e i) j))
      (Descent.factorsCell R Q ty tz) (Descent.factorsCell bR bQ τy τz) :=
  Pseudofunctor.OverCell.bicategoricalComp (Pseudofunctor.OverCell.refl _) <|
    Pseudofunctor.OverCell.bicategoricalComp ((overCell_assocUnit.whiskerRight _).whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalComp (hR.whiskerRight _) <|
    Pseudofunctor.OverCell.bicategoricalComp (hQ.whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalComp ((((overCell_leftComp nxz nzx i).inv.comp
      ((overCell_leftMap₂ hz i).comp overCell_tensorIdIso)).whiskerRight _).whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalComp
      ((overCell_assocUnit.inv.whiskerRight _).whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalComp ((overCell_rightComp nxy nyx j).inv.comp
      ((overCell_rightMap₂ hy j).comp overCell_tensorIdIso)) <|
    Pseudofunctor.OverCell.refl _

end Factors

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {M : Type u₂} [Bicategory.{w₂, v₂} M] {C : MonoidalBicategory M}
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {MD : MonoidalBicategory D}
  {H : CentralHomomorphism Br C} {K : CentralHomomorphism Br MD}
  {Φ : MonoidalHomomorphismData C.tensorUnit MD.tensorUnit}
  {τ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp Φ.toPseudofunctor}
  {T : TensorOver (Descent.hom H) (Descent.hom K) Φ τ} (S : ∀ a, BraidingOver T a)

/-- **Images of objects that centralize.** Along half-braidings over one another, the image of a
half-braided object that centralizes `H` centralizes `K`. -/
theorem Centralizes.image (hτ : ∀ a, Bicategory.IsEquivalence (τ.app a))
    (hS : ∀ {a b : Z} (f : a ⟶ b),
      CellsOver (S a).square (S b).square (τ.naturality f) (H.cell f) (K.cell f))
    (hT : ∀ a b : Z, CellsOver (tensorBraidSquares (S a).square (S b).square)
      (S (MZ.tensorObj a b)).square (T.square a b) (H.tensorLift a b) (K.tensorLift a b))
    {X : HalfBraided C} {Y : HalfBraided MD} (hXY : IsBraidedImage Φ X Y) (hX : Centralizes H X) :
    Centralizes K Y := by
  obtain ⟨e, sq, he, hn, hm⟩ := hXY
  obtain ⟨t, ht, hW⟩ := hX
  have hE (a : Z) : Bicategory.IsEquivalence (Φ.tensorEnd e (τ.app a)) :=
    isEquivalence_tensorEnd he (hτ a)
  have h (a : Z) : ∃ t' : Y.braiding.app (K.obj a) ≫ (K.halfBraiding a).app Y.obj ≅ 𝟙 _,
      Φ.toPseudofunctor.OverCell
        (Φ.toPseudofunctor.compOver (sq (τ.app a)) ((S a).square e))
        (Φ.toPseudofunctor.idOver (Φ.tensorEnd e (τ.app a))) t'.hom (t a).hom :=
    ⟨Pseudofunctor.under₂Iso (hE a) _ _ (t a), Pseudofunctor.overCell_under₂ (hE a) _ _ _⟩
  choose t' ht' using h
  refine ⟨t', fun {a b} g => ?_, fun y z => ?_⟩
  · exact Pseudofunctor.OverCell.unique_under (hE b)
      ((Pseudofunctor.OverCell.pasteNat (hn _ _ (hτ a) (τ.naturality g)) (hS g e he)).comp
        (((ht' a).whiskerRight _).comp (Pseudofunctor.OverCell.leftUnitor_hom _)))
      (((ht' b).whiskerLeft _).comp (Pseudofunctor.OverCell.rightUnitor_hom _)) (ht g)
  obtain ⟨W, hW, hWt⟩ := hW y z
  have hyz := isEquivalence_tensorEnd (hτ y) (hτ z)
  have hE' := isEquivalence_tensorEnd he hyz
  obtain ⟨W', hW'⟩ : ∃ W' : Y.braiding.app (MD.tensorObj (K.obj y) (K.obj z)) ≫
        tensorFamily (K.halfBraiding y).app (K.halfBraiding z).app Y.obj ≅ 𝟙 _,
      Φ.toPseudofunctor.OverCell
        (Φ.toPseudofunctor.compOver (sq (Φ.tensorEnd (τ.app y) (τ.app z)))
          (tensorBraidSquares (S y).square (S z).square e)) (Φ.toPseudofunctor.idOver _)
        W'.hom W.hom :=
    ⟨Pseudofunctor.under₂Iso hE' _ _ W, Pseudofunctor.overCell_under₂ hE' _ _ _⟩
  refine ⟨W', ?_, ?_⟩
  · exact Pseudofunctor.OverCell.unique_under (hE (MZ.tensorObj y z))
      ((hW'.whiskerRight _).comp (Pseudofunctor.OverCell.unitSquare _))
      ((Pseudofunctor.OverCell.sqVPaste (hn _ _ hyz (T.square y z)).inv (hT y z e he).inv).comp
        ((ht' (MZ.tensorObj y z)).whiskerLeft _)) hW
  · exact Pseudofunctor.OverCell.unique_under
      (isEquivalence_tensorEnd (isEquivalence_tensorEnd he (hτ y)) (hτ z))
      (overCell_tensorCellAt _ _ hW')
      (overCell_factorsCellAt _ _ (hm _ _ (hτ y) (hτ z)) (overCell_hexagonCell e) (ht' y)
        (ht' z)) hWt

end FurtherProofs.EmergentFermions
