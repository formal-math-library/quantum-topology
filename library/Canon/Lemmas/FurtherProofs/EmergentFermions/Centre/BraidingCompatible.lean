/-
The squares of the braiding of half-braided objects lie in the centre.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CompatibleCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CrossMonoidality
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CrossSquare

/-!
# The squares of the braiding of half-braided objects

The braiding of two half-braided objects is a half-braiding of the first, and its cells are the
`braidingCell`.  It is natural for 1-morphisms of the centre in both objects by the squares
`crossSquare`.  We show that these squares are 2-morphisms of the centre.

## Main results

* `FurtherProofs.EmergentFermions.squares_squareComm`: the squares of a half-braiding commute with
  those of a braiding.
* `FurtherProofs.EmergentFermions.braidingCell_crossSquare_squareComm`: the cells of the braiding
  are natural in the first object too.
* `FurtherProofs.EmergentFermions.cellCompatible_crossSquare`.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u} [Bicategory.{w, v} C]

/-- A modification law between vertical pastings of squares, from one between their legs. -/
theorem squareComm_of_legsComm {o o' r r' s s' t t' : C} {F : o ⟶ o'} {F' : r ⟶ r'} {G : s ⟶ s'}
    {G' : t ⟶ t'} {a₁ : o ⟶ r} {a₁' : o' ⟶ r'} {a₂ : s ⟶ t} {a₂' : s' ⟶ t'} {h : o ⟶ s}
    {h' : o' ⟶ s'} {k : r ⟶ t} {k' : r' ⟶ t'} {T : F ≫ h' ≅ h ≫ G} {T' : F' ≫ k' ≅ k ≫ G'}
    {A : a₁ ≫ k ≅ h ≫ a₂} {A' : a₁' ≫ k' ≅ h' ≫ a₂'} {ρ : F ≫ a₁' ≅ a₁ ≫ F'}
    {τ : G ≫ a₂' ≅ a₂ ≫ G'}
    (H : LegsComm (sqVPaste T A') (sqVPaste A T') ρ.hom τ.hom) :
    SquareComm (CategoryTheory.Bicategory.pasteNat ρ T')
      (CategoryTheory.Bicategory.pasteNat T τ) A.hom A'.hom := by
  have H' := congrArg (fun z => (α_ F a₁' k').inv ≫ z ≫ (α_ h a₂ G').inv) H
  simpa [LegsComm, SquareComm, sqVPaste, CategoryTheory.Bicategory.pasteNat] using H'.symm

variable {MC : MonoidalBicategory C} {a a' : C} {h : TwoHalfBraiding MC a}
  {h' : TwoHalfBraiding MC a'}

/-- The squares of a half-braiding satisfy the modification law for the squares of the braiding at a
1-morphism of the centre. -/
theorem squares_squareComm {p : a ⟶ a'} {γ : CellOver MC.toTensorAssociator h.app h'.app p}
    (hγ : CellNatural h.squares h'.squares γ) {c c' x x' : C} {u : c ⟶ c'} {v : x ⟶ x'}
    {f : c ⟶ x} {f' : c' ⟶ x'} (σ : u ≫ f' ≅ f ≫ v) :
    SquareComm
      (CategoryTheory.Bicategory.pasteNat (MC.tensorNat (idNat p) σ) (crossSquare h.squares γ v))
      (CategoryTheory.Bicategory.pasteNat (crossSquare h.squares γ u) (MC.tensorNat σ (idNat p)))
      (h.squares f).hom (h'.squares f').hom := by
  refine squareComm_of_legsComm ?_
  have hη : CellCompatible (HigherFusion.compCell γ (idCell h'.app))
      (HigherFusion.compCell (idCell h.app) γ) (idNat p).hom :=
    (cellCompatible_rightUnitor γ).comp
      (CellCompatible.symm (e := λ_ p) (cellCompatible_leftUnitor γ))
  have h₁ := legsComm_crossSquare_comp hγ (idCell h'.app) u f'
  have h₂ := crossSquare_naturality hη σ.hom
  have h₃ := LegsComm.inv (tensorator MC.tensor _ _ _ _) (tensorator MC.tensor _ _ _ _)
    (legsComm_crossSquare_comp (γ := idCell h.app) (cellNatural_idCell _) γ f v)
  rw [crossSquare_idCell] at h₁ h₃
  convert (h₁.comp h₂).comp h₃ using 1 <;> exact (Category.assoc _ _ _).symm

/-- The cells of the braiding of two half-braided objects are natural in both objects and in the
object that is passed. -/
theorem braidingCell_crossSquare_squareComm (p : TwoHalfBraiding.Hom h h') {c c' x x' : C}
    {l : BraidFamily MC.toTensorAssociator c} {l' : BraidFamily MC.toTensorAssociator c'}
    {r : c ⟶ c'} {g : x ⟶ x'}
    (υ : MC.tensorHom r g ≫ l' x' ≅ l x ≫ MC.tensorHom g r) :
    SquareComm
      (CategoryTheory.Bicategory.pasteNat
        (MC.tensorNat (crossSquare h.squares p.cell r) (idNat g))
        (tensorSquare υ (crossSquare h.squares p.cell g)))
      (CategoryTheory.Bicategory.pasteNat (tensorSquare (crossSquare h.squares p.cell g) υ)
        (MC.tensorNat (idNat g) (crossSquare h.squares p.cell r)))
      (braidingCell h.squares h.monoidality l x).hom
      (braidingCell h'.squares h'.monoidality l' x').hom := by
  simp only [braidingCell, tensorFamily, bicategoricalIsoComp, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat' first
    | with_reducible exact SquareComm.refl _
    | with_reducible apply SquareComm.comp
    | with_reducible apply SquareComm.whiskerLeft
    | with_reducible apply SquareComm.whiskerRight
    | with_reducible exact SquareComm.associator_hom _ _ _
    | with_reducible exact SquareComm.associator_inv _ _ _
    | with_reducible exact SquareComm.leftUnitor_hom _
    | with_reducible exact SquareComm.leftUnitor_inv _
    | with_reducible exact SquareComm.rightUnitor_hom _
    | with_reducible exact (SquareComm.rightUnitor_hom _).inv (ρ_ _) (ρ_ _)
    | with_reducible exact MC.assocUnitIso_inv_squareComm _ _ _
    | with_reducible exact MC.assocUnitIso_squareComm _ _ _
    | with_reducible exact MC.assocCounitIso_squareComm _ _ _
    | with_reducible exact MC.assocCounitIso_inv_squareComm _ _ _
    | with_reducible exact monoidality_crossSquare p _ _
    | with_reducible exact (monoidality_crossSquare p _ _).inv _ _
    | with_reducible exact (squares_squareComm p.natural _).inv _ _

/-- **The squares of the braiding** of half-braided objects are 2-morphisms of the centre. -/
theorem cellCompatible_crossSquare {b b' : C} {g : TwoHalfBraiding MC b}
    {g' : TwoHalfBraiding MC b'} (p : TwoHalfBraiding.Hom h h') (q : TwoHalfBraiding.Hom g g') :
    CellCompatible
      (HigherFusion.compCell (HigherFusion.tensorCell p.cell q.cell)
        (braidingCell h'.squares h'.monoidality g'.app))
      (HigherFusion.compCell (braidingCell h.squares h.monoidality g.app)
        (HigherFusion.tensorCell q.cell p.cell))
      (crossSquare h.squares p.cell q.hom).hom := by
  refine cellCompatible_of_squareComm _ fun x => ?_
  have H := braidingCell_crossSquare_squareComm p (q.cell x)
  rw [crossSquare_id] at H
  exact H

end FurtherProofs.EmergentFermions

end
