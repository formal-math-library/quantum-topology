/-
Braided homomorphism data lifted along a braided homomorphism.
-/
import Canon.Lemmas.Bicategory.LiftAxioms
import Canon.Lemmas.FurtherProofs.EmergentFermions.OverBraiding

/-!
# The lift of a braided homomorphism

Let `H` be braided homomorphism data that are an equivalence on every category of 1-cells, and
`G` braided homomorphism data into its target.  The lift of `G` along `H` has a braiding cell
over that of `G` (`liftU`), which makes it braided (`liftBraidedData`), and it satisfies (BHA1)
or (BHA2) if `G` and `H` do.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace CategoryTheory.Bicategory.BraidedMonoidalHomomorphismData

open MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {S : TensorAssociator M} {S' : TensorAssociator M'} {T : TensorAssociator N}
  {π : Pentagonator S} {π' : Pentagonator S'} {σ : Pentagonator T}
  {hπ : π.Associahedron} {hπ' : π'.Associahedron} {hσ : σ.Associahedron}
  {U : TensorUnit S} {U' : TensorUnit S'} {V : TensorUnit T}
  {ν : TwoUnitors U} {ν' : TwoUnitors U'} {ξ : TwoUnitors V}
  {Br : BraidedMonoidalBicategory S π hπ U ν} {Br' : BraidedMonoidalBicategory S' π' hπ' U' ν'}
  {Br₀ : BraidedMonoidalBicategory T σ hσ V ξ}
  {H : BraidedMonoidalHomomorphismData Br Br'} {G : BraidedMonoidalHomomorphismData Br₀ Br'}
  [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
  (E : Pseudofunctor.Ends H.toPseudofunctor G.toPseudofunctor)

/-- The braiding cell over that of `G`. -/
def liftU (a b : N) : TensorComparison.BraidingCell (liftχ E) Br₀ Br a b :=
  H.toPseudofunctor.reflect₂Iso (isEquivalence_tensorEnd (E.isEquivalence a) (E.isEquivalence b))
    (H.toPseudofunctor.compOver (H.braidSquareAt (E.app a) (E.app b)) (χSquareOver E b a))
    (H.toPseudofunctor.compOver (χSquareOver E a b) (E.square (Br₀.braiding.bApp a b)))
    (G.u a b)

/-- The braiding cell lies over that of `G`. -/
theorem overCell_liftU (a b : N) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.braidSquareAt (E.app a) (E.app b)) (χSquareOver E b a))
      (H.toPseudofunctor.compOver (χSquareOver E a b) (E.square (Br₀.braiding.bApp a b)))
      (G.u a b).hom (liftU E a b).hom :=
  H.toPseudofunctor.overCell_reflect₂
    (isEquivalence_tensorEnd (E.isEquivalence a) (E.isEquivalence b)) _ _ _

/-- The braiding cells of the lift are natural. -/
theorem liftU_naturality : TensorComparison.BraidingCellNatural (liftχ E) (liftU E) := by
  intro A B A' B' f g
  exact Pseudofunctor.OverCell.unique
    (isEquivalence_tensorEnd (E.isEquivalence A) (E.isEquivalence B))
    (((overCell_liftU E A' B').whiskerLeft _).comp
      (Pseudofunctor.OverCell.pasteNat (overCell_liftχNat E f g)
        (E.overCell_mapSquare (Br₀.braiding.bNat f g))))
    ((Pseudofunctor.OverCell.pasteNat (overCell_bNat (E.square f) (E.square g))
      (overCell_liftχNat E g f)).comp ((overCell_liftU E A B).whiskerRight _))
    (G.u_naturality f g)

/-- The lift of the braided homomorphism data `G`. -/
def liftBraidedData : BraidedMonoidalHomomorphismData Br₀ Br where
  toMonoidalHomomorphismData := liftData E
  u := liftU E
  u_naturality := liftU_naturality E

/-- The outer braiding square of the lift lies over that of `G`. -/
theorem overCell_liftBraidOuter (a b c : N) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.braidSquareAt (E.app a) (H.tensorEnd (E.app b) (E.app c)))
        (endOver E (χSquareOver E b c) (H.toPseudofunctor.idOver (E.app a))))
      (H.toPseudofunctor.compOver
        (endOver E (H.toPseudofunctor.idOver (E.app a)) (χSquareOver E b c))
        (E.square (Br₀.braiding.bApp a (T.tensorObj b c))))
      (G.braidOuter a b c).hom ((liftBraidedData E).braidOuter a b c).hom :=
  Pseudofunctor.OverCell.pasteNat
    (overCell_bNat (H.toPseudofunctor.idOver (E.app a)) (χSquareOver E b c)).inv
    (overCell_liftU E a (T.tensorObj b c))

/-- The lift of data with (BHA1) along data with (BHA1) has (BHA1). -/
theorem liftBraidedData_bha1 (hG : G.BHA1) (hH : H.BHA1) : (liftBraidedData E).BHA1 := by
  refine (bha1_iff _).2 fun A B C => ?_
  exact Pseudofunctor.OverCell.legsComm (isEquivalence_assocEnd E A B C)
    (Pseudofunctor.OverCell.sqVPaste (overCell_liftωSquare E A B C)
      (Pseudofunctor.OverCell.sqVPaste (overCell_liftBraidOuter E A B C)
        (overCell_liftωSquare E B C A)))
    (Pseudofunctor.OverCell.sqVPaste
      (overCell_liftTensorSquare E (overCell_liftU E A B) (overCell_liftIdSquare E C))
      (Pseudofunctor.OverCell.sqVPaste (overCell_liftωSquare E B A C)
        (overCell_liftTensorSquare E (overCell_liftIdSquare E B) (overCell_liftU E A C))))
    (overCell_hexR _ _ _ hH)
    ((E.overCell_mapComp₃ _ _ _).inv.comp <|
      (E.overCell_map₂ _).comp (E.overCell_mapComp₃ _ _ _))
    ((bha1_iff G).1 hG A B C)

/-- The square of inverse associators of the lift lies over that of `G`. -/
theorem overCell_liftωStarSquare (a b c : N) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (ωInvSquareAt (E.app a) (E.app b) (E.app c))
        (endOver E (χSquareOver E a b) (H.toPseudofunctor.idOver (E.app c))))
      (H.toPseudofunctor.compOver
        (endOver E (H.toPseudofunctor.idOver (E.app a)) (χSquareOver E b c))
        (E.square (T.assocInvApp a b c)))
      (G.ωStarSquare a b c).hom ((liftBraidedData E).ωStarSquare a b c).hom := by
  rw [ωStarSquare_eq, ωStarSquare_eq]
  exact Pseudofunctor.OverCell.mateSquare
    ((E.overCell_mapId _).inv.comp <| (E.overCell_map₂ _).comp (E.overCell_mapComp _ _))
    overCell_assocCounit (overCell_liftωSquare E a b c)

/-- The outer braiding square at `(a ⊗ b, c)` of the lift lies over that of `G`. -/
theorem overCell_liftBraidOuterLeft (a b c : N) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.braidSquareAt (H.tensorEnd (E.app a) (E.app b)) (E.app c))
        (endOver E (H.toPseudofunctor.idOver (E.app c)) (χSquareOver E a b)))
      (H.toPseudofunctor.compOver
        (endOver E (χSquareOver E a b) (H.toPseudofunctor.idOver (E.app c)))
        (E.square (Br₀.braiding.bApp (T.tensorObj a b) c)))
      (G.braidOuterLeft a b c).hom ((liftBraidedData E).braidOuterLeft a b c).hom :=
  Pseudofunctor.OverCell.pasteNat
    (overCell_bNat (χSquareOver E a b) (H.toPseudofunctor.idOver (E.app c))).inv
    (overCell_liftU E (T.tensorObj a b) c)

/-- The lift of data with (BHA2) along data with (BHA2) has (BHA2). -/
theorem liftBraidedData_bha2 (hG : G.BHA2) (hH : H.BHA2) : (liftBraidedData E).BHA2 := by
  refine (bha2_iff _).2 fun A B C => ?_
  exact Pseudofunctor.OverCell.legsComm
    (isEquivalence_tensorEnd (E.isEquivalence A)
      (isEquivalence_tensorEnd (E.isEquivalence B) (E.isEquivalence C)))
    (Pseudofunctor.OverCell.sqVPaste (overCell_liftωStarSquare E A B C)
      (Pseudofunctor.OverCell.sqVPaste (overCell_liftBraidOuterLeft E A B C)
        (overCell_liftωStarSquare E C A B)))
    (Pseudofunctor.OverCell.sqVPaste
      (overCell_liftTensorSquare E (overCell_liftIdSquare E A) (overCell_liftU E B C))
      (Pseudofunctor.OverCell.sqVPaste (overCell_liftωStarSquare E A C B)
        (overCell_liftTensorSquare E (overCell_liftU E A C) (overCell_liftIdSquare E B))))
    (overCell_hexS _ _ _ hH)
    ((E.overCell_mapComp₃ _ _ _).inv.comp <|
      (E.overCell_map₂ _).comp (E.overCell_mapComp₃ _ _ _))
    ((bha2_iff G).1 hG A B C)

end CategoryTheory.Bicategory.BraidedMonoidalHomomorphismData

end
