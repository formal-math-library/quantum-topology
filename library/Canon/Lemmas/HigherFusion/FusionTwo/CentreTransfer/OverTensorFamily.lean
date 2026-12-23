/-
The operations of the centre over the same operations along a monoidal homomorphism.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.OverFamily
import Canon.Lemmas.Bicategory.LiftComparison

/-!
# Tensor products of families of braidings over tensor products

Along homomorphism data `H` with (HTA1) that are an equivalence on every category of 1-cells, the
composite half-braiding, its squares and monoidality cells, the cells of the associator and of
the braiding and the hexagonator of the centre lie over the same data.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace HigherFusion

open CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']

section

variable {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S}
  {U' : TensorUnit S'} {H : MonoidalHomomorphismData U U'}
  {P Q P₁ Q₁ : M'} {X Y X₁ Y₁ : M} {e : P ⟶ H.obj X} {d : Q ⟶ H.obj Y}
  {e₁ : P₁ ⟶ H.obj X₁} {d₁ : Q₁ ⟶ H.obj Y₁}
  {hA : BraidFamily S X} {hD : BraidFamily S' P} {kA : BraidFamily S Y} {kD : BraidFamily S' Q}
  {hA₁ : BraidFamily S X₁} {hD₁ : BraidFamily S' P₁} {kA₁ : BraidFamily S Y₁}
  {kD₁ : BraidFamily S' Q₁}

/-- The squares of a composite half-braiding. -/
abbrev tensorBraidSquares (sq : BraidSquares H e hA hD) (sk : BraidSquares H d kA kD) :
    BraidSquares H (H.tensorEnd e d) (tensorFamily hA kA) (tensorFamily hD kD) := fun _ _ i =>
  H.toPseudofunctor.compOver (H.ωSquareAt e d i)
    (H.toPseudofunctor.compOver (H.tensorSquare (H.toPseudofunctor.idOver e) (sk i))
      (H.toPseudofunctor.compOver (ωInvSquareAt e i d)
        (H.toPseudofunctor.compOver (H.tensorSquare (sq i) (H.toPseudofunctor.idOver d))
          (H.ωSquareAt i e d))))

variable [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
  {sq : BraidSquares H e hA hD} {sk : BraidSquares H d kA kD}
  {sq₁ : BraidSquares H e₁ hA₁ hD₁} {sk₁ : BraidSquares H d₁ kA₁ kD₁}

/-- Squares of composite half-braidings lie over one another. -/
theorem SquaresNatural.tensor (he : Bicategory.IsEquivalence e) (hd : Bicategory.IsEquivalence d)
    {nA : FamilySquares S hA} {nD : FamilySquares S' hD} {mA : FamilySquares S kA}
    {mD : FamilySquares S' kD} (hn : SquaresNatural sq nA nD) (hm : SquaresNatural sk mA mD) :
    SquaresNatural (tensorBraidSquares sq sk) (tensorFamilySquares nA mA)
      (tensorFamilySquares nD mD) :=
  fun _ _ _ _ i i' hi _ _ n =>
    ((overCell_tensor overCell_tensorIdIso_inv (Pseudofunctor.OverCell.refl _)).whiskerRight
      _).comp <|
    (Pseudofunctor.OverCell.pasteNat (overCell_assocNat _ _ n) <|
      Pseudofunctor.OverCell.pasteNat
        (overCell_tensorNat (Pseudofunctor.OverCell.idNat _) (hm i i' hi n)) <|
      Pseudofunctor.OverCell.pasteNat
        (overCell_assocInvNat (isEquivalence_tensorEnd he (isEquivalence_tensorEnd hi hd)) _ n _) <|
      Pseudofunctor.OverCell.pasteNat
        (overCell_tensorNat (hn i i' hi n) (Pseudofunctor.OverCell.idNat _))
        (overCell_assocNat n _ _)).comp <|
    (overCell_tensor (Pseudofunctor.OverCell.refl _) overCell_tensorIdIso).whiskerLeft _

/-- Tensored cells lie over tensored cells. -/
theorem CellsOver.tensor (he : Bicategory.IsEquivalence e) (hd : Bicategory.IsEquivalence d)
    {f : P ⟶ P₁} {g : Q ⟶ Q₁} {p : X ⟶ X₁} {q : Y ⟶ Y₁} {nf : f ≫ e₁ ≅ e ≫ H.map p}
    {ng : g ≫ d₁ ≅ d ≫ H.map q} {γA : CellOver S hA hA₁ p} {γD : CellOver S' hD hD₁ f}
    {δA : CellOver S kA kA₁ q} {δD : CellOver S' kD kD₁ g} (hγ : CellsOver sq sq₁ nf γA γD)
    (hδ : CellsOver sk sk₁ ng δA δD) :
    CellsOver (tensorBraidSquares sq sk) (tensorBraidSquares sq₁ sk₁) (H.tensorSquare nf ng)
      (tensorCell γA δA) (tensorCell γD δD) :=
  fun _ _ i hi =>
    Pseudofunctor.OverCell.pasteNat (overCell_assocNat nf ng _) <|
      Pseudofunctor.OverCell.pasteNat
        (overCell_tensorNat (Pseudofunctor.OverCell.idNat _) (hδ i hi)) <|
      Pseudofunctor.OverCell.pasteNat
        (overCell_assocInvNat (isEquivalence_tensorEnd he (isEquivalence_tensorEnd hi hd))
          nf _ ng) <|
      Pseudofunctor.OverCell.pasteNat
        (overCell_tensorNat (hγ i hi) (Pseudofunctor.OverCell.idNat _))
        (overCell_assocNat _ nf ng)

omit [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] in
/-- The hexagonator of the centre lies over the hexagonator of the centre. -/
theorem overCell_hexagonCell {z : M'} {x : M} (i : z ⟶ H.obj x) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (ωInvSquareAt e d i)
        (H.toPseudofunctor.compOver (tensorBraidSquares sq sk i) (ωInvSquareAt i e d)))
      (H.toPseudofunctor.compOver (H.tensorSquare (H.toPseudofunctor.idOver e) (sk i))
        (H.toPseudofunctor.compOver (ωInvSquareAt e i d)
          (H.tensorSquare (sq i) (H.toPseudofunctor.idOver d))))
      (hexagonCell hD kD z).hom (hexagonCell hA kA x).hom :=
  Pseudofunctor.OverCell.bicategoricalIsoComp
    (Pseudofunctor.OverCell.refl (H.toPseudofunctor.compOver (ωInvSquareAt e d i)
      (H.toPseudofunctor.compOver
        (H.toPseudofunctor.compOver (H.ωSquareAt e d i)
          (H.toPseudofunctor.compOver (H.tensorSquare (H.toPseudofunctor.idOver e) (sk i))
            (H.toPseudofunctor.compOver (ωInvSquareAt e i d)
              (H.toPseudofunctor.compOver (H.tensorSquare (sq i) (H.toPseudofunctor.idOver d))
                (H.ωSquareAt i e d)))))
        (ωInvSquareAt i e d)))) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp (overCell_assocCounit.whiskerRight _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp (overCell_assocUnit.inv.whiskerLeft _) <|
    Pseudofunctor.OverCell.refl _

end

section

variable {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}
  [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
  {P Q R : M'} {X Y Z : M} {e : P ⟶ H.obj X} {d : Q ⟶ H.obj Y} {c : R ⟶ H.obj Z}
  {hA : BraidFamily MB.toTensorAssociator X} {hD : BraidFamily MB'.toTensorAssociator P}
  {kA : BraidFamily MB.toTensorAssociator Y} {kD : BraidFamily MB'.toTensorAssociator Q}
  {lA : BraidFamily MB.toTensorAssociator Z} {lD : BraidFamily MB'.toTensorAssociator R}
  {sq : BraidSquares H e hA hD} {sk : BraidSquares H d kA kD} {sl : BraidSquares H c lA lD}
  (hH : H.HTA1 MB MB') (he : Bicategory.IsEquivalence e) (hd : Bicategory.IsEquivalence d)
  (hc : Bicategory.IsEquivalence c)

section

variable {z w : M'} {x y : M} (i : z ⟶ H.obj x) (j : w ⟶ H.obj y)
  (hi : Bicategory.IsEquivalence i) (hj : Bicategory.IsEquivalence j)

include hH in
omit [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] in
/-- The associators moved to the outside lie over one another. -/
theorem overCell_middleAssociators :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.toPseudofunctor.idOver e) (H.ωSquareAt i j d))
        (H.toPseudofunctor.compOver (ωInvSquareAt e i (H.tensorEnd j d))
          (ωInvSquareAt (H.tensorEnd e i) j d)))
      (H.toPseudofunctor.compOver (ωInvSquareAt e (H.tensorEnd i j) d)
        (H.tensorSquare (ωInvSquareAt e i j) (H.toPseudofunctor.idOver d)))
      (middleAssociators (a := P) (b := Q) MB'.pentagonator z w).hom
      (middleAssociators (a := X) (b := Y) MB.pentagonator x y).hom :=
  Pseudofunctor.OverCell.bicategoricalIsoComp (Pseudofunctor.OverCell.refl _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp (overCell_assocCounit.inv.whiskerRight _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      (((overCell_pentagonLeftIso e i j d hH).inv.whiskerRight _).whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp (overCell_assocUnit.inv.whiskerLeft _) <|
    Pseudofunctor.OverCell.refl _

include hH in
omit [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] in
/-- The interchange past a pentagonator lies over it. -/
theorem overCell_interchangePast :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.tensorSquare (sq i) (H.toPseudofunctor.idOver d))
          (H.toPseudofunctor.idOver j))
        (H.toPseudofunctor.compOver
          (H.tensorSquare (H.ωSquareAt i e d) (H.toPseudofunctor.idOver j))
          (H.toPseudofunctor.compOver (H.ωSquareAt i (H.tensorEnd e d) j)
            (H.toPseudofunctor.compOver
              (H.tensorSquare (H.toPseudofunctor.idOver i) (H.ωSquareAt e d j))
              (H.tensorSquare (H.toPseudofunctor.idOver i)
                (H.tensorSquare (H.toPseudofunctor.idOver e) (sk j)))))))
      (H.toPseudofunctor.compOver (H.ωSquareAt (H.tensorEnd e i) d j)
        (H.toPseudofunctor.compOver
          (H.tensorSquare (H.toPseudofunctor.idOver (H.tensorEnd e i)) (sk j))
          (H.toPseudofunctor.compOver
            (H.tensorSquare (sq i) (H.toPseudofunctor.idOver (H.tensorEnd j d)))
            (H.ωSquareAt i e (H.tensorEnd j d)))))
      (interchangePast MB'.pentagonator hD kD z w).hom
      (interchangePast MB.pentagonator hA kA x y).hom :=
  Pseudofunctor.OverCell.bicategoricalIsoComp (Pseudofunctor.OverCell.refl _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      (((overCell_pentagonator hH _ _ _ _).whiskerRight _).whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      (((overCell_assocNat _ _ _).comp ((overCell_tensor (Pseudofunctor.OverCell.refl _)
        overCell_tensorIdIso).whiskerLeft _)).whiskerRight _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      (((overCell_assocNat _ _ _).inv.comp ((overCell_tensor overCell_tensorIdIso
        (Pseudofunctor.OverCell.refl _)).whiskerRight _)).whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      (((overCell_tensorInterchange (sq i) (sk j)).whiskerRight _).whiskerLeft _) <|
    Pseudofunctor.OverCell.refl _

include hH he hi hd hj in
/-- Half-braidings gathered on the right lie over one another. -/
theorem overCell_gatherRight :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.tensorSquare (H.toPseudofunctor.idOver e) (sk i))
          (H.toPseudofunctor.idOver j))
        (H.toPseudofunctor.compOver
          (H.tensorSquare (ωInvSquareAt e i d) (H.toPseudofunctor.idOver j))
          (H.toPseudofunctor.compOver (H.ωSquareAt (H.tensorEnd e i) d j)
            (H.tensorSquare (H.toPseudofunctor.idOver (H.tensorEnd e i)) (sk j)))))
      (H.toPseudofunctor.compOver (H.ωSquareAt e (H.tensorEnd d i) j)
        (H.toPseudofunctor.compOver
          (H.tensorSquare (H.toPseudofunctor.idOver e)
            (H.tensorSquare (sk i) (H.toPseudofunctor.idOver j)))
          (H.toPseudofunctor.compOver
            (H.tensorSquare (H.toPseudofunctor.idOver e) (H.ωSquareAt i d j))
            (H.toPseudofunctor.compOver
              (H.tensorSquare (H.toPseudofunctor.idOver e)
                (H.tensorSquare (H.toPseudofunctor.idOver i) (sk j)))
              (ωInvSquareAt e i (H.tensorEnd j d))))))
      (gatherRight (a := P) MB'.pentagonator kD z w).hom
      (gatherRight (a := X) MB.pentagonator kA x y).hom :=
  Pseudofunctor.OverCell.bicategoricalIsoComp (Pseudofunctor.OverCell.refl _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      (((overCell_pentagonLeftIso e i d j hH).whiskerRight _).whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      ((((overCell_tensor overCell_tensorIdIso_inv
          (Pseudofunctor.OverCell.refl _)).whiskerLeft _).comp
        (overCell_assocInvNat (isEquivalence_tensorEnd he
          (isEquivalence_tensorEnd hi (isEquivalence_tensorEnd hd hj))) _ _
            (sk j)).inv).whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      ((overCell_assocNat _ _ _).whiskerRight _) <|
    Pseudofunctor.OverCell.refl _

include hH he hi hd hj in
/-- Half-braidings gathered on the left lie over one another. -/
theorem overCell_gatherLeft :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare (sq i) (H.toPseudofunctor.idOver (H.tensorEnd j d)))
        (H.toPseudofunctor.compOver (H.ωSquareAt i e (H.tensorEnd j d))
          (H.toPseudofunctor.compOver
            (H.tensorSquare (H.toPseudofunctor.idOver i) (ωInvSquareAt e j d))
            (H.tensorSquare (H.toPseudofunctor.idOver i)
              (H.tensorSquare (sq j) (H.toPseudofunctor.idOver d))))))
      (H.toPseudofunctor.compOver (ωInvSquareAt (H.tensorEnd e i) j d)
        (H.toPseudofunctor.compOver
          (H.tensorSquare (H.tensorSquare (sq i) (H.toPseudofunctor.idOver j))
            (H.toPseudofunctor.idOver d))
          (H.toPseudofunctor.compOver
            (H.tensorSquare (H.ωSquareAt i e j) (H.toPseudofunctor.idOver d))
            (H.toPseudofunctor.compOver
              (H.tensorSquare (H.tensorSquare (H.toPseudofunctor.idOver i) (sq j))
                (H.toPseudofunctor.idOver d))
              (H.ωSquareAt i (H.tensorEnd j e) d)))))
      (gatherLeft (b := Q) MB'.pentagonator hD z w).hom
      (gatherLeft (b := Y) MB.pentagonator hA x y).hom :=
  Pseudofunctor.OverCell.bicategoricalIsoComp (Pseudofunctor.OverCell.refl _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      (((overCell_pentagonRightIso i e j d hH).whiskerRight _).whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      ((overCell_assocNat _ _ _).inv.whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      ((((overCell_tensor (Pseudofunctor.OverCell.refl _)
          overCell_tensorIdIso_inv).whiskerRight _).comp
        (overCell_assocInvNat (isEquivalence_tensorEnd (isEquivalence_tensorEnd he hi)
          (isEquivalence_tensorEnd hj hd)) (sq i) _ _)).whiskerRight _) <|
    Pseudofunctor.OverCell.refl _

end

include hH he hd in
/-- Monoidality cells of composite half-braidings lie over one another. -/
theorem SquaresMonoidal.tensor {RA : ∀ x y, MonoidalityCell MB.toTensorAssociator hA x y}
    {RD : ∀ z w, MonoidalityCell MB'.toTensorAssociator hD z w}
    {SA : ∀ x y, MonoidalityCell MB.toTensorAssociator kA x y}
    {SD : ∀ z w, MonoidalityCell MB'.toTensorAssociator kD z w}
    (hR : SquaresMonoidal sq RA RD) (hS : SquaresMonoidal sk SA SD) :
    SquaresMonoidal (tensorBraidSquares sq sk)
      (tensorMonoidality MB.pentagonator RA SA) (tensorMonoidality MB'.pentagonator RD SD) :=
  fun _ _ _ _ i j hi hj => Pseudofunctor.OverCell.inv <|
    ((((overCell_rightComp _ _ j).comp <| ((overCell_rightComp _ _ j).comp <|
        ((overCell_rightComp _ _ j).comp
          ((overCell_rightComp _ _ j).whiskerLeft _)).whiskerLeft _).whiskerLeft
            _).whiskerRight _).comp <|
      Pseudofunctor.OverCell.bicategoricalIsoComp
        ((((overCell_leftComp _ _ i).comp <| ((overCell_leftComp _ _ i).comp <|
          ((overCell_leftComp _ _ i).comp
            ((overCell_leftComp _ _ i).whiskerLeft _)).whiskerLeft _).whiskerLeft
              _).whiskerLeft _).whiskerLeft _) <|
      Pseudofunctor.OverCell.bicategoricalIsoComp
        (((overCell_interchangePast hH i j).whiskerRight _).whiskerLeft _) <|
      Pseudofunctor.OverCell.bicategoricalIsoComp
        (((overCell_gatherRight hH he hd i j hi hj).whiskerRight _).whiskerLeft _) <|
      Pseudofunctor.OverCell.bicategoricalIsoComp
        (((overCell_tensorLeftIso3 e (hS i j hi hj).inv).whiskerRight _).whiskerLeft _) <|
      Pseudofunctor.OverCell.bicategoricalIsoComp
        ((overCell_pentagonator hH e d i j).whiskerRight _) <|
      Pseudofunctor.OverCell.bicategoricalIsoComp
        (((overCell_gatherLeft hH he hd i j hi hj).whiskerRight _).whiskerLeft _) <|
      Pseudofunctor.OverCell.bicategoricalIsoComp
        (((overCell_middleAssociators hH i j).whiskerRight _).whiskerLeft _) <|
      Pseudofunctor.OverCell.bicategoricalIsoComp
        (((overCell_tensorRightIso3 d (hR i j hi hj).inv).whiskerRight _).whiskerLeft _) <|
      Pseudofunctor.OverCell.bicategoricalIsoComp
        (((overCell_whiskerTensorRight d overCell_assocCounit.inv).inv.whiskerRight
          _).whiskerLeft _) <|
      Pseudofunctor.OverCell.bicategoricalIsoComp
        ((overCell_pentagonator hH i j e d).whiskerLeft _) <|
      Pseudofunctor.OverCell.refl _)

include hH in
omit [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] in
/-- The cells of the associator of the centre lie over one another. -/
theorem cellsOver_associatorCell :
    CellsOver (tensorBraidSquares (tensorBraidSquares sq sk) sl)
      (tensorBraidSquares sq (tensorBraidSquares sk sl)) (H.ωSquareAt e d c)
      (associatorCell MB.pentagonator hA kA lA) (associatorCell MB'.pentagonator hD kD lD) :=
  fun _ _ i _ =>
    Pseudofunctor.OverCell.bicategoricalIsoComp
      ((((overCell_leftComp _ _ e).comp <| ((overCell_leftComp _ _ e).comp <|
        ((overCell_leftComp _ _ e).comp
          ((overCell_leftComp _ _ e).whiskerLeft _)).whiskerLeft _).whiskerLeft
            _).whiskerRight _).whiskerLeft _ |>.whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      ((overCell_pentagonator hH e d c i).whiskerRight _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      ((((overCell_assocNat _ _ _).inv.comp ((overCell_tensor overCell_tensorIdIso
        (Pseudofunctor.OverCell.refl _)).whiskerRight _)).whiskerRight _).whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      (((overCell_pentagonRightIso e d i c hH).whiskerRight _).whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      (((overCell_assocNat _ _ _).inv.whiskerRight _).whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      (((overCell_pentagonLeftIso e i d c hH).inv.whiskerRight _).whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      (((((overCell_tensor (Pseudofunctor.OverCell.refl _)
          overCell_tensorIdIso_inv).whiskerLeft _).comp
        (overCell_assocNat _ _ _).inv).whiskerRight _).whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      ((overCell_pentagonator hH i e d c).inv.whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      ((((overCell_rightComp _ _ c).comp <| ((overCell_rightComp _ _ c).comp <|
        ((overCell_rightComp _ _ c).comp
          ((overCell_rightComp _ _ c).whiskerLeft _)).whiskerLeft _).whiskerLeft
            _).inv.whiskerRight _).whiskerLeft _) <|
    Pseudofunctor.OverCell.refl _

include hc in
omit [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] in
/-- The cells of the braiding of the centre lie over one another. -/
theorem cellsOver_braidingCell {nA : FamilySquares MB.toTensorAssociator hA}
    {nD : FamilySquares MB'.toTensorAssociator hD}
    {RA : ∀ x y, MonoidalityCell MB.toTensorAssociator hA x y}
    {RD : ∀ z w, MonoidalityCell MB'.toTensorAssociator hD z w}
    (hn : SquaresNatural sq nA nD) (hR : SquaresMonoidal sq RA RD)
    (hcx : ∀ ⦃z : M'⦄ ⦃x : M⦄ (i : z ⟶ H.obj x), Bicategory.IsEquivalence i →
      Bicategory.IsEquivalence (H.tensorEnd c i)) :
    CellsOver (tensorBraidSquares sq sl) (tensorBraidSquares sl sq) (sq c)
      (braidingCell nA RA lA) (braidingCell nD RD lD) :=
  fun _ _ i hi =>
    Pseudofunctor.OverCell.bicategoricalIsoComp
      (Pseudofunctor.OverCell.refl (H.toPseudofunctor.compOver
        (H.tensorSquare (sq c) (H.toPseudofunctor.idOver i))
        (H.toPseudofunctor.compOver (H.ωSquareAt c e i)
          (H.toPseudofunctor.compOver (H.tensorSquare (H.toPseudofunctor.idOver c) (sq i))
            (H.toPseudofunctor.compOver (ωInvSquareAt c i e)
              (H.toPseudofunctor.compOver (H.tensorSquare (sl i) (H.toPseudofunctor.idOver e))
                (H.ωSquareAt i c e))))))) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp ((hR c i hc hi).inv.whiskerRight _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      ((overCell_assocUnit.inv.whiskerRight _).whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      (((hn _ _ (hcx i hi) (sl i)).inv.whiskerRight _).whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      ((overCell_assocCounit.inv.whiskerRight _).whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp ((hR i c hi hc).whiskerLeft _) <|
    Pseudofunctor.OverCell.refl _

end

end HigherFusion
