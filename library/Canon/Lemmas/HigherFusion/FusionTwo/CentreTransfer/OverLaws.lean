/-
The two sides of the laws of half-braidings over one another.
-/
import Canon.Lemmas.Bicategory.OverInterchange
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.OverFamily
import Canon.Lemmas.Bicategory.LiftComparison

/-!
# The laws of half-braidings over one another

Both sides of the naturality of monoidality cells, of the cocycle law and of the naturality and
monoidality of cells over a 1-cell lie over the same sides along a monoidal homomorphism.  So
these laws pass from one bicategory to the other.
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
  {P P' : M'} {X X' : M} {e : P ⟶ H.obj X} {e' : P' ⟶ H.obj X'}
  {hA : BraidFamily S X} {hD : BraidFamily S' P} {hA' : BraidFamily S X'}
  {hD' : BraidFamily S' P'}

/-- The square under the source of a monoidality cell. -/
abbrev monoidalitySourceOver (sq : BraidSquares H e hA hD) {z w : M'} {x y : M}
    (i : z ⟶ H.obj x) (j : w ⟶ H.obj y) :=
  H.toPseudofunctor.compOver (H.ωSquareAt e i j)
    (H.toPseudofunctor.compOver (sq (H.tensorEnd i j)) (H.ωSquareAt i j e))

/-- The square under the target of a monoidality cell. -/
abbrev monoidalityTargetOver (sq : BraidSquares H e hA hD) {z w : M'} {x y : M}
    (i : z ⟶ H.obj x) (j : w ⟶ H.obj y) :=
  H.toPseudofunctor.compOver (H.tensorSquare (sq i) (H.toPseudofunctor.idOver j))
    (H.toPseudofunctor.compOver (H.ωSquareAt i e j)
      (H.tensorSquare (H.toPseudofunctor.idOver i) (sq j)))

variable {sq : BraidSquares H e hA hD} {sq' : BraidSquares H e' hA' hD'}

section Monoidality

variable {nA : FamilySquares S hA} {nD : FamilySquares S' hD}
  (hn : SquaresNatural sq nA nD) {z z' w w' : M'} {x x' y y' : M}
  {i : z ⟶ H.obj x} {i' : z' ⟶ H.obj x'} {j : w ⟶ H.obj y} {j' : w' ⟶ H.obj y'}
  {u : z ⟶ z'} {v : w ⟶ w'} {g : x ⟶ x'} {g' : y ⟶ y'}
  (n : u ≫ i' ≅ i ≫ H.map g) (m : v ≫ j' ≅ j ≫ H.map g')

include hn in
/-- The side of the naturality of monoidality through the later cell lies over one. -/
theorem overCell_monoidalityNatLeft {RA : MonoidalityCell S hA x' y'}
    {RD : MonoidalityCell S' hD z' w'}
    (hR : H.toPseudofunctor.OverCell (monoidalitySourceOver sq i' j')
      (monoidalityTargetOver sq i' j') RD.hom RA.hom)
    (hi : Bicategory.IsEquivalence i) (hj : Bicategory.IsEquivalence j) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.tensorSquare (H.toPseudofunctor.idOver e) n) m)
        (monoidalitySourceOver sq i' j'))
      (H.toPseudofunctor.compOver (monoidalityTargetOver sq i j)
        (H.tensorSquare n (H.tensorSquare m (H.toPseudofunctor.idOver e))))
      (S'.tensorHom (S'.tensorHom (𝟙 P) u) v ◁ RD.hom ≫
        (pasteNat (S'.tensorNat (nD u) (idNat v))
          (pasteNat (S'.assocNat u (𝟙 P) v) (S'.tensorNat (idNat u) (nD v)))).hom)
      (S.tensorHom (S.tensorHom (𝟙 X) g) g' ◁ RA.hom ≫
        (pasteNat (S.tensorNat (nA g) (idNat g'))
          (pasteNat (S.assocNat g (𝟙 X) g') (S.tensorNat (idNat g) (nA g')))).hom) :=
  (hR.whiskerLeft _).comp <|
    Pseudofunctor.OverCell.pasteNat
      (overCell_tensorNat (hn i i' hi n) (Pseudofunctor.OverCell.idNat m)) <|
    Pseudofunctor.OverCell.pasteNat (overCell_assocNat n _ m) <|
      overCell_tensorNat (Pseudofunctor.OverCell.idNat n) (hn j j' hj m)

include hn in
/-- The side of the naturality of monoidality through the earlier cell lies over one. -/
theorem overCell_monoidalityNatRight {RA : MonoidalityCell S hA x y}
    {RD : MonoidalityCell S' hD z w}
    (hR : H.toPseudofunctor.OverCell (monoidalitySourceOver sq i j)
      (monoidalityTargetOver sq i j) RD.hom RA.hom)
    (hi : Bicategory.IsEquivalence i) (hj : Bicategory.IsEquivalence j) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.tensorSquare (H.toPseudofunctor.idOver e) n) m)
        (monoidalitySourceOver sq i' j'))
      (H.toPseudofunctor.compOver (monoidalityTargetOver sq i j)
        (H.tensorSquare n (H.tensorSquare m (H.toPseudofunctor.idOver e))))
      ((pasteNat (S'.assocNat (𝟙 P) u v)
          (pasteNat (nD (S'.tensorHom u v)) (S'.assocNat u v (𝟙 P)))).hom ≫
        RD.hom ▷ S'.tensorHom u (S'.tensorHom v (𝟙 P)))
      ((pasteNat (S.assocNat (𝟙 X) g g')
          (pasteNat (nA (S.tensorHom g g')) (S.assocNat g g' (𝟙 X)))).hom ≫
        RA.hom ▷ S.tensorHom g (S.tensorHom g' (𝟙 X))) :=
  (Pseudofunctor.OverCell.pasteNat (overCell_assocNat _ n m) <|
      Pseudofunctor.OverCell.pasteNat
        (hn _ _ (isEquivalence_tensorEnd hi hj) (H.tensorSquare n m))
        (overCell_assocNat n m _)).comp (hR.whiskerRight _)

end Monoidality

section Hom

variable {f : P ⟶ P'} {p : X ⟶ X'} (nf : f ≫ e' ≅ e ≫ H.map p) {γA : CellOver S hA hA' p}
  {γD : CellOver S' hD hD' f} {nA : FamilySquares S hA} {nD : FamilySquares S' hD}
  {nA' : FamilySquares S hA'} {nD' : FamilySquares S' hD'}
  {z z' : M'} {x x' : M} {i : z ⟶ H.obj x} {i' : z' ⟶ H.obj x'} {u : z ⟶ z'} {g : x ⟶ x'}
  (n : u ≫ i' ≅ i ≫ H.map g)

/-- The side of the naturality of cells through the later cell lies over one. -/
theorem overCell_cellNatLeft (hn : SquaresNatural sq nA nD) (hi : Bicategory.IsEquivalence i)
    {cA : S.tensorHom p (𝟙 x') ≫ hA' x' ≅ hA x' ≫ S.tensorHom (𝟙 x') p}
    {cD : S'.tensorHom f (𝟙 z') ≫ hD' z' ≅ hD z' ≫ S'.tensorHom (𝟙 z') f}
    (hγ : H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare nf (H.toPseudofunctor.idOver i')) (sq' i'))
      (H.toPseudofunctor.compOver (sq i') (H.tensorSquare (H.toPseudofunctor.idOver i') nf))
      cD.hom cA.hom) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare (H.toPseudofunctor.idOver e) n)
        (H.toPseudofunctor.compOver (H.tensorSquare nf (H.toPseudofunctor.idOver i')) (sq' i')))
      (H.toPseudofunctor.compOver
        (H.toPseudofunctor.compOver (sq i) (H.tensorSquare (H.toPseudofunctor.idOver i) nf))
        (H.tensorSquare n (H.toPseudofunctor.idOver e')))
      (S'.tensorHom (𝟙 P) u ◁ cD.hom ≫
        (pasteNat (nD u) (S'.tensorInterchange u f)).hom)
      (S.tensorHom (𝟙 X) g ◁ cA.hom ≫
        (pasteNat (nA g) (S.tensorInterchange g p)).hom) :=
  (hγ.whiskerLeft _).comp <|
    Pseudofunctor.OverCell.pasteNat (hn i i' hi n) (overCell_tensorInterchange n nf)

/-- The side of the naturality of cells through the earlier cell lies over one. -/
theorem overCell_cellNatRight (hn' : SquaresNatural sq' nA' nD')
    (hi : Bicategory.IsEquivalence i)
    {cA : S.tensorHom p (𝟙 x) ≫ hA' x ≅ hA x ≫ S.tensorHom (𝟙 x) p}
    {cD : S'.tensorHom f (𝟙 z) ≫ hD' z ≅ hD z ≫ S'.tensorHom (𝟙 z) f}
    (hγ : H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare nf (H.toPseudofunctor.idOver i)) (sq' i))
      (H.toPseudofunctor.compOver (sq i) (H.tensorSquare (H.toPseudofunctor.idOver i) nf))
      cD.hom cA.hom) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare (H.toPseudofunctor.idOver e) n)
        (H.toPseudofunctor.compOver (H.tensorSquare nf (H.toPseudofunctor.idOver i')) (sq' i')))
      (H.toPseudofunctor.compOver
        (H.toPseudofunctor.compOver (sq i) (H.tensorSquare (H.toPseudofunctor.idOver i) nf))
        (H.tensorSquare n (H.toPseudofunctor.idOver e')))
      ((pasteNat (S'.tensorInterchange f u).symm (nD' u)).hom ≫
        cD.hom ▷ S'.tensorHom u (𝟙 P'))
      ((pasteNat (S.tensorInterchange p g).symm (nA' g)).hom ≫
        cA.hom ▷ S.tensorHom g (𝟙 X')) :=
  (Pseudofunctor.OverCell.pasteNat (overCell_tensorInterchange nf n).inv (hn' i i' hi n)).comp
    (hγ.whiskerRight _)

variable {nf} {w : M'} {y : M} {j : w ⟶ H.obj y}

/-- The side of the monoidality of cells through the later cells lies over one. -/
theorem overCell_cellMonoidalLeft (hγ : CellsOver sq sq' nf γA γD)
    (hi : Bicategory.IsEquivalence i) (hj : Bicategory.IsEquivalence j)
    {RA : MonoidalityCell S hA' x y} {RD : MonoidalityCell S' hD' z w}
    (hR : H.toPseudofunctor.OverCell (monoidalitySourceOver sq' i j)
      (monoidalityTargetOver sq' i j) RD.hom RA.hom) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.tensorSquare nf (H.toPseudofunctor.idOver i))
          (H.toPseudofunctor.idOver j))
        (monoidalitySourceOver sq' i j))
      (H.toPseudofunctor.compOver (monoidalityTargetOver sq i j)
        (H.tensorSquare (H.toPseudofunctor.idOver i)
          (H.tensorSquare (H.toPseudofunctor.idOver j) nf)))
      (S'.tensorHom (S'.tensorHom f (𝟙 z)) (𝟙 w) ◁ RD.hom ≫
        (pasteNat (S'.tensorNat (γD z) (idNat (𝟙 w)))
          (pasteNat (S'.assocNat (𝟙 z) f (𝟙 w)) (S'.tensorNat (idNat (𝟙 z)) (γD w)))).hom)
      (S.tensorHom (S.tensorHom p (𝟙 x)) (𝟙 y) ◁ RA.hom ≫
        (pasteNat (S.tensorNat (γA x) (idNat (𝟙 y)))
          (pasteNat (S.assocNat (𝟙 x) p (𝟙 y)) (S.tensorNat (idNat (𝟙 x)) (γA y)))).hom) :=
  (hR.whiskerLeft _).comp <|
    Pseudofunctor.OverCell.pasteNat
      (overCell_tensorNat (hγ i hi) (Pseudofunctor.OverCell.idNat _)) <|
    Pseudofunctor.OverCell.pasteNat (overCell_assocNat _ nf _) <|
      overCell_tensorNat (Pseudofunctor.OverCell.idNat _) (hγ j hj)

/-- The side of the monoidality of cells through the earlier cell lies over one. -/
theorem overCell_cellMonoidalRight (hγ : CellsOver sq sq' nf γA γD)
    (hi : Bicategory.IsEquivalence i) (hj : Bicategory.IsEquivalence j)
    {RA : MonoidalityCell S hA x y} {RD : MonoidalityCell S' hD z w}
    (hR : H.toPseudofunctor.OverCell (monoidalitySourceOver sq i j)
      (monoidalityTargetOver sq i j) RD.hom RA.hom) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.tensorSquare nf (H.toPseudofunctor.idOver i))
          (H.toPseudofunctor.idOver j))
        (monoidalitySourceOver sq' i j))
      (H.toPseudofunctor.compOver (monoidalityTargetOver sq i j)
        (H.tensorSquare (H.toPseudofunctor.idOver i)
          (H.tensorSquare (H.toPseudofunctor.idOver j) nf)))
      ((pasteNat (S'.assocNat f (𝟙 z) (𝟙 w))
          (pasteNat (cellAtTensor γD z w) (S'.assocNat (𝟙 z) (𝟙 w) f))).hom ≫
        RD.hom ▷ S'.tensorHom (𝟙 z) (S'.tensorHom (𝟙 w) f))
      ((pasteNat (S.assocNat p (𝟙 x) (𝟙 y))
          (pasteNat (cellAtTensor γA x y) (S.assocNat (𝟙 x) (𝟙 y) p))).hom ≫
        RA.hom ▷ S.tensorHom (𝟙 x) (S.tensorHom (𝟙 y) p)) :=
  (Pseudofunctor.OverCell.pasteNat (overCell_assocNat nf _ _) <|
      Pseudofunctor.OverCell.pasteNat (hγ.cellAtTensor (isEquivalence_tensorEnd hi hj))
        (overCell_assocNat _ _ nf)).comp (hR.whiskerRight _)

end Hom

end

section Cocycle

variable {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}
  {P : M'} {X : M} {e : P ⟶ H.obj X} {hA : BraidFamily MB.toTensorAssociator X}
  {hD : BraidFamily MB'.toTensorAssociator P} {sq : BraidSquares H e hA hD}
  {RA : ∀ x y, MonoidalityCell MB.toTensorAssociator hA x y}
  {RD : ∀ z w, MonoidalityCell MB'.toTensorAssociator hD z w}
  (hH : H.HTA1 MB MB') (hR : SquaresMonoidal sq RA RD) {z w r : M'} {x y t : M}
  {i : z ⟶ H.obj x} {j : w ⟶ H.obj y} {l : r ⟶ H.obj t} (hi : Bicategory.IsEquivalence i)
  (hj : Bicategory.IsEquivalence j) (hl : Bicategory.IsEquivalence l)

/-- The square under the source of the cocycle law. -/
abbrev cocycleSourceOver (sq : BraidSquares H e hA hD) (i : z ⟶ H.obj x) (j : w ⟶ H.obj y)
    (l : r ⟶ H.obj t) :=
  H.toPseudofunctor.compOver (H.tensorSquare (H.ωSquareAt e i j) (H.toPseudofunctor.idOver l))
    (H.toPseudofunctor.compOver (H.ωSquareAt e (H.tensorEnd i j) l)
      (H.toPseudofunctor.compOver (sq (H.tensorEnd (H.tensorEnd i j) l))
        (H.toPseudofunctor.compOver (H.ωSquareAt (H.tensorEnd i j) l e)
          (H.ωSquareAt i j (H.tensorEnd l e)))))

/-- The square under the target of the cocycle law. -/
abbrev cocycleTargetOver (sq : BraidSquares H e hA hD) (i : z ⟶ H.obj x) (j : w ⟶ H.obj y)
    (l : r ⟶ H.obj t) :=
  H.toPseudofunctor.compOver
    (H.tensorSquare (H.tensorSquare (sq i) (H.toPseudofunctor.idOver j))
      (H.toPseudofunctor.idOver l))
    (H.toPseudofunctor.compOver (H.tensorSquare (H.ωSquareAt i e j) (H.toPseudofunctor.idOver l))
      (H.toPseudofunctor.compOver (H.ωSquareAt i (H.tensorEnd e j) l)
        (H.toPseudofunctor.compOver
          (H.tensorSquare (H.toPseudofunctor.idOver i) (H.ωSquareAt e j l))
          (H.toPseudofunctor.compOver
            (H.tensorSquare (H.toPseudofunctor.idOver i) (sq (H.tensorEnd j l)))
            (H.tensorSquare (H.toPseudofunctor.idOver i) (H.ωSquareAt j l e))))))

include hH hR hi hj hl in
/-- The side of the cocycle law through the naturality of the half-braiding lies over one. -/
theorem overCell_cocycleA {nA : FamilySquares MB.toTensorAssociator hA}
    {nD : FamilySquares MB'.toTensorAssociator hD} (hn : SquaresNatural sq nA nD) :
    H.toPseudofunctor.OverCell (cocycleSourceOver sq i j l) (cocycleTargetOver sq i j l)
      (cocycleA MB'.pentagonator nD RD z w r) (cocycleA MB.pentagonator nA RA x y t) :=
  Pseudofunctor.OverCell.bicategoricalComp (Pseudofunctor.OverCell.refl _) <|
    Pseudofunctor.OverCell.bicategoricalComp
      ((overCell_pentagonator hH i j l e).inv.whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalComp
      (((hn _ _ (isEquivalence_tensorEnd (isEquivalence_tensorEnd hi hj) hl)
        (H.ωSquareAt i j l)).inv.whiskerLeft _).whiskerRight _) <|
    Pseudofunctor.OverCell.bicategoricalComp
      ((overCell_pentagonator hH e i j l).whiskerRight _) <|
    Pseudofunctor.OverCell.bicategoricalComp
      (((hR i (H.tensorEnd j l) hi (isEquivalence_tensorEnd hj hl)).whiskerLeft _).whiskerRight
        _) <|
    Pseudofunctor.OverCell.bicategoricalComp
      ((((overCell_tensor (Pseudofunctor.OverCell.refl _)
          overCell_tensorIdIso_inv).whiskerLeft _).comp
        (overCell_assocNat _ _ _).inv).whiskerRight _) <|
    Pseudofunctor.OverCell.bicategoricalComp
      (((overCell_pentagonator hH i e j l).inv.whiskerLeft _).whiskerRight _) <|
    Pseudofunctor.OverCell.refl _

include hH hR hi hj hl in
/-- The side of the cocycle law through two monoidality cells lies over one. -/
theorem overCell_cocycleB :
    H.toPseudofunctor.OverCell (cocycleSourceOver sq i j l) (cocycleTargetOver sq i j l)
      (cocycleB MB'.pentagonator RD z w r) (cocycleB MB.pentagonator RA x y t) :=
  Pseudofunctor.OverCell.bicategoricalComp (Pseudofunctor.OverCell.refl _) <|
    Pseudofunctor.OverCell.bicategoricalComp
      (((hR (H.tensorEnd i j) l (isEquivalence_tensorEnd hi hj) hl).whiskerLeft _).whiskerRight
        _) <|
    Pseudofunctor.OverCell.bicategoricalComp
      ((((overCell_tensor overCell_tensorIdIso_inv
          (Pseudofunctor.OverCell.refl _)).whiskerRight _).comp
        (overCell_assocNat _ _ _)).whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalComp
      (((overCell_pentagonator hH i j e l).inv.whiskerLeft _).whiskerRight _) <|
    Pseudofunctor.OverCell.bicategoricalComp
      ((overCell_tensorRightIso3 l (hR i j hi hj)).whiskerRight _) <|
    Pseudofunctor.OverCell.bicategoricalComp
      (((overCell_assocNat _ _ _).whiskerLeft _).whiskerRight _) <|
    Pseudofunctor.OverCell.bicategoricalComp
      ((overCell_tensorLeftIso3 i (hR j l hj hl).inv).whiskerLeft _) <|
    Pseudofunctor.OverCell.refl _

end Cocycle

end HigherFusion
