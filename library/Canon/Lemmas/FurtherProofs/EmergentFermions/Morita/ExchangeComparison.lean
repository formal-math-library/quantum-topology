/-
1-morphisms of half-braided endofunctors commute with the exchange.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.CellSquares

/-!
# 1-morphisms of half-braided endofunctors and the exchange

A 1-morphism `f : X ⟶ Y` of half-braided endofunctors of a module 2-category comes with cells over
the half-braidings. At an object these compare the exchange of `X` with the endofunctors, followed
by `f`, with `f` followed by the exchange of `Y`. They are natural, and the cell at a composite of
two endofunctors is pasted from those at the factors. So they are the comparison of a transformation
of module 2-functors over the endofunctors.

* `FurtherProofs.EmergentFermions.sharpHomSquare`: the cell at an object.
* `FurtherProofs.EmergentFermions.sharpComparison`: the comparison.
* `FurtherProofs.EmergentFermions.sharpComparison_natural`,
  `FurtherProofs.EmergentFermions.sharpComparison_assoc`: it is natural and associative.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

/-- A square read from a cell, read back. -/
theorem core_squareOfCell {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {p q p' q' : Q} {F f : p ⟶ q}
    {G g : p' ⟶ q'} {h' : q ⟶ q'} {h : p ⟶ p'} (r : F ≅ f) (l : G ≅ g) (γ : F ≫ h' ≅ h ≫ G) :
    whiskerRightIso r.symm h' ≪≫ (whiskerLeftIso h l.symm ≪≫ γ.symm).symm =
      whiskerRightIso r.symm h' ≪≫ γ ≪≫ whiskerLeftIso h l := by
  ext
  simp

open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  {X Y : HalfBraided (LinearModuleEnd.monoidal k A)} {G G' : LinearModuleEnd k A}
  (f : X ⟶ Y)

/-- A 1-morphism of half-braided endofunctors, as a transformation. -/
abbrev sharpHom : (sharpFunctor X).toPseudofunctor ⟶ (sharpFunctor Y).toPseudofunctor :=
  (TwoHalfBraiding.Hom.hom f).hom.trans

/-- The cell of a 1-morphism of half-braided endofunctors, at an object. -/
def sharpHomSquare (G : LinearModuleEnd k A) (m : M) :
    G.1.map ((sharpHom f).app m) ≫ sharpApp Y G m ≅
      sharpApp X G m ≫ (sharpHom f).app (G.1.obj m) :=
  endSquareAt (TwoHalfBraiding.Hom.cell f G) m

/-- The cell reads as its square. -/
theorem reads_sharpHomSquare (G : LinearModuleEnd k A) (m : M) :
    Reads (cellApp k A (TwoHalfBraiding.Hom.cell f G).hom m)
      (readComp (OppEnd.readLeft k A G (TwoHalfBraiding.Hom.hom f) m) (Iso.refl _))
      (readComp (Iso.refl _) (OppEnd.readRight k A (TwoHalfBraiding.Hom.hom f) G m))
      (sharpHomSquare f G m).hom :=
  reads_endSquareAt (TwoHalfBraiding.Hom.cell f G) m

/-- The cell is natural in the object. -/
theorem squareComm_sharpHomSquare (G : LinearModuleEnd k A) {m m' : M} (x : m ⟶ m') :
    SquareComm
      (pasteNat (G.1.toPseudofunctor.mapSquare ((sharpHom f).naturality x))
        ((Y.braiding.app G).hom.trans.naturality x))
      (pasteNat ((X.braiding.app G).hom.trans.naturality x)
        ((sharpHom f).naturality (G.1.map x)))
      (sharpHomSquare f G m).hom (sharpHomSquare f G m').hom := by
  have h : SquareComm (C := M) _ _ (cellApp k A (TwoHalfBraiding.Hom.cell f G).hom m)
      (cellApp k A (TwoHalfBraiding.Hom.cell f G).hom m') :=
    (TwoHalfBraiding.Hom.cell f G).hom.hom.1.as.naturality x
  exact ((SquareComm.inv _ _ (squareComm_readLeft k A G (TwoHalfBraiding.Hom.hom f)
    x)).whiskerRight _).comp (h.comp ((squareComm_readRight k A (TwoHalfBraiding.Hom.hom f) G
      x).whiskerLeft _))

/-- The cell is natural in the endofunctor. -/
theorem squareComm_sharpSquare (θ : G ⟶ G') (m : M) :
    SquareComm
      (pasteNat (θ.hom.trans.naturality ((sharpHom f).app m)).symm (sharpSquare Y θ m))
      (pasteNat (sharpSquare X θ m) ((sharpHom f).naturality (θ.hom.trans.app m)))
      (sharpHomSquare f G m).hom (sharpHomSquare f G' m).hom :=
  (cellsCommute_iff_endSquareAt θ _ _).1 (TwoHalfBraiding.Hom.natural f θ) m

/-- The cell of a 1-morphism at a composite of endofunctors. -/
theorem sharpHomSquare_comp (G H : LinearModuleEnd k A) (m : M) :
    H.1.map (G.1.map ((sharpHom f).app m)) ◁ (sharpSplit Y G H m).hom ≫
        (pasteNat (H.1.toPseudofunctor.mapSquare (sharpHomSquare f G m))
          (sharpHomSquare f H (G.1.obj m))).hom =
      (sharpHomSquare f ((LinearModuleEnd.monoidal k A).tensorObj G H) m).hom ≫
        (sharpSplit X G H m).hom ▷ (sharpHom f).app (H.1.obj (G.1.obj m)) :=
  (cellsPaste_iff_endSquareAt _ _ _).1 (TwoHalfBraiding.Hom.monoidal f G H) m

/-- The cells of a 1-morphism of half-braided endofunctors as a comparison of module 2-functors. -/
def sharpComparison (G : LinearModuleEnd k A) (m : M) :
    (sharpFunctor X).χApp G m ≫ (sharpHom f).app ((evalModule k A).actObj G m) ≅
      (evalModule k A).actHom (𝟙 G) ((sharpHom f).app m) ≫ (sharpFunctor Y).χApp G m :=
  whiskerLeftIso _ (OppEnd.readRight k A (TwoHalfBraiding.Hom.hom f) G m).symm ≪≫
    (cellIso k A (TwoHalfBraiding.Hom.cell f G) m).symm

/-- The square of the comparison is the cell at an object. -/
theorem comparisonSquare_sharpComparison (G : LinearModuleEnd k A) (m : M) :
    comparisonSquare (P := sharpFunctor X) (Q := sharpFunctor Y) (t := sharpHom f)
      (sharpComparison f) G m = sharpHomSquare f G m :=
  core_squareOfCell (Q := M) _ _ _

/-- The comparison is natural. -/
theorem sharpComparison_natural : ComparisonNatural (F := sharpFunctor X) (G := sharpFunctor Y)
    (t := sharpHom f) (sharpComparison f) := by
  refine (comparisonNatural_iff _).2 ⟨fun G m m' x ↦ ?_, fun θ m ↦ ?_⟩
  · rw [exchangeNat_sharpFunctor, exchangeNat_sharpFunctor, comparisonSquare_sharpComparison,
      comparisonSquare_sharpComparison]
    exact squareComm_sharpHomSquare f G x
  · rw [exchangeSquare_sharpFunctor, exchangeSquare_sharpFunctor, comparisonSquare_sharpComparison,
      comparisonSquare_sharpComparison]
    exact squareComm_sharpSquare f θ m

/-- The comparison is compatible with composites of endofunctors. -/
theorem sharpComparison_assoc : ComparisonAssoc (F := sharpFunctor X) (G := sharpFunctor Y)
    (t := sharpHom f) (sharpComparison f) := by
  refine (comparisonAssoc_iff _).2 fun G H m ↦ ?_
  rw [exchangeSplit_sharpFunctor, exchangeSplit_sharpFunctor, comparisonSquare_sharpComparison,
    comparisonSquare_sharpComparison, comparisonSquare_sharpComparison]
  exact sharpHomSquare_comp f H G m

end FurtherProofs.EmergentFermions

end
