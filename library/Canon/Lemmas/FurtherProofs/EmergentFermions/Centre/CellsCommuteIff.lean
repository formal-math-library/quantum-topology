/-
Cells over 1-morphisms between half-braidings of module endofunctors that commute with a 1-morphism.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.Interchange
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CellMonoidalIff
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.NaturalSquare

/-!
# Naturality of cells of module endofunctors at an object

Two cells over a 1-morphism between half-braidings of module endofunctors commute with the
naturality squares at a 1-morphism `g` if and only if their squares do at every object.

* `FurtherProofs.EmergentFermions.cellsCommute_iff`
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {P P' : LinearModuleEnd k A} {h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator P}
  {h' : BraidFamily (OppEnd.monoidal k A).toTensorAssociator P'}

/-- **Cells commute with naturality squares if and only if they do at the objects.** -/
theorem cellsCommute_iff (n : FamilySquares (OppEnd.monoidal k A).toTensorAssociator h)
    (n' : FamilySquares (OppEnd.monoidal k A).toTensorAssociator h') {f : P ⟶ P'}
    {X X' : LinearModuleEnd k A} (g : X ⟶ X') (γ : CellAt h h' f X) (γ' : CellAt h h' f X') :
    CellsCommute n n' g γ γ' ↔ ∀ m : M, SquareComm
      (CategoryTheory.Bicategory.pasteNat (f.hom.trans.naturality (g.hom.trans.app m))
        (natSquare k A n' g m))
      (CategoryTheory.Bicategory.pasteNat (natSquare k A n g m)
        (g.hom.trans.naturality (f.hom.trans.app m)).symm)
      (squareAt k A γ m).hom (squareAt k A γ' m).hom := by
  let S := tensorAssociator k A
  have hq {X : LinearModuleEnd k A} (γ : CellAt h h' f X) (m : M) : Reads (cellApp k A γ.hom m)
      (readComp (readRight k A f X m) (Iso.refl _)) (readComp (Iso.refl _) (readLeft k A X f m))
      (squareAt k A γ m).hom := core_readsSquare (Q := M) _ _ (cellIso k A γ m)
  have hn {P : LinearModuleEnd k A} {h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator P}
      (n : FamilySquares (OppEnd.monoidal k A).toTensorAssociator h) (m : M) :
      Reads (cellApp k A (n g).hom m) (readComp (readLeft k A P g m) (Iso.refl _))
        (readComp (Iso.refl _) (readRight k A g P m)) (natSquare k A n g m).hom :=
    core_readsSquare (Q := M) _ _ (cellIso k A (n g) m)
  have key (m : M) : cellApp k A (S.tensorHom (𝟙 P) g ◁ γ'.hom ≫
        (CategoryTheory.Bicategory.pasteNat (n g) (S.tensorInterchange g f)).hom) m =
      cellApp k A ((CategoryTheory.Bicategory.pasteNat (S.tensorInterchange f g).symm (n' g)).hom ≫
        γ.hom ▷ S.tensorHom g (𝟙 P')) m ↔ SquareComm
      (CategoryTheory.Bicategory.pasteNat (f.hom.trans.naturality (g.hom.trans.app m))
        (natSquare k A n' g m))
      (CategoryTheory.Bicategory.pasteNat (natSquare k A n g m)
        (g.hom.trans.naturality (f.hom.trans.app m)).symm)
      (squareAt k A γ m).hom (squareAt k A γ' m).hom := by
    have l : Reads _ _ _ _ := (Reads.whiskerLeft (ep := readLeft k A P g m) (hq γ' m)).comp
      (Reads.pasteNat (n := cellIso k A (n g) m) (m := cellIso k A (S.tensorInterchange g f) m)
        (N' := (g.hom.trans.naturality (f.hom.trans.app m)).symm) (hn n m)
        (reads_tensorInterchange k A g f m))
    have r : Reads _ _ _ _ := (Reads.pasteNat (n := cellIso k A (S.tensorInterchange f g).symm m)
        (N := f.hom.trans.naturality (g.hom.trans.app m)) (m := cellIso k A (n' g) m)
        (Reads.inv (η := cellIso k A (S.tensorInterchange f g) m)
          (η' := (f.hom.trans.naturality (g.hom.trans.app m)).symm)
          (reads_tensorInterchange k A f g m)) (hn n' m)).comp
      (Reads.whiskerRight (ep := readRight k A g P' m) (hq γ m))
    exact reads_eq_iff l r
  exact ⟨fun H m ↦ (key m).1 (congrArg (fun θ ↦ cellApp k A θ m) H),
    fun H ↦ InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
      fun m ↦ (key m).2 (H m)))⟩

end FurtherProofs.EmergentFermions

end
