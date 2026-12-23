/-
The cells over images of half-braided endofunctors are natural, monoidal and functorial.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.IdentityCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeComposite
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SharpCell

/-!
# Laws of the cells over 1-morphisms of half-braided endofunctors

The cell over a 1-morphism `f` of half-braided endofunctors at a module 2-functor `Y` over the
endofunctors reads as the exchange of `Y` with `f`. So the cells are natural and monoidal in `Y`,
compatible with 2-morphisms, and those of identities and composites are identities and composites.

* `FurtherProofs.EmergentFermions.cellSquare_sharpCell`: the square of the cell.
* `FurtherProofs.EmergentFermions.sharpCell_natural`,
  `FurtherProofs.EmergentFermions.sharpCell_monoidal`: naturality and monoidality.
* `FurtherProofs.EmergentFermions.sharpCell_map₂`: 2-morphisms.
* `FurtherProofs.EmergentFermions.sharpCell_id`,
  `FurtherProofs.EmergentFermions.sharpCell_comp`: identities and composites.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open FarTopology.Fusion.OppEnd (cellSquare cellCompatible_of_overCell cellSquare_compCell)
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- A square whose sides are replaced and put back. -/
theorem core_squareRead {p q p' q' : Q} {F f : p ⟶ q} {G g : p' ⟶ q'} {h' : q ⟶ q'} {h : p ⟶ p'}
    (r : F ≅ f) (l : G ≅ g) (σ : f ≫ h' ≅ h ≫ g) :
    whiskerRightIso r.symm h' ≪≫ (whiskerRightIso r h' ≪≫ σ ≪≫ whiskerLeftIso h l.symm) ≪≫
      whiskerLeftIso h l = σ := by
  ext
  simp

/-- Identities inserted in a composite and dropped again. -/
theorem core_passSplitRefl {o p q : Q} {F f : o ⟶ p} {G g : p ⟶ q} (e : F ≅ f) (e' : G ≅ g) :
    (ρ_ (f ≫ g)).symm ≪≫ (λ_ _).symm ≪≫ ((λ_ _ ≪≫ ρ_ _) ≪≫ (readComp e (λ_ _ ≪≫ e')).symm) ≪≫
      readComp e (readComp (Iso.refl (𝟙 p)) e') ≪≫ whiskerLeftIso f (λ_ g) = Iso.refl (f ≫ g) := by
  ext
  simp [readComp]

/-- Squares commute with identities of their ends if and only if they are equal. -/
theorem core_monoidalRefl_iff {a b c d : Q} {f : a ⟶ b} {g : c ⟶ d} {x : a ⟶ c} {y : b ⟶ d}
    {s : x ≅ x} {s' : y ≅ y} (hs : s = Iso.refl x) (hs' : s' = Iso.refl y) {P P' : f ≫ y ≅ x ≫ g} :
    f ◁ s'.hom ≫ P.hom = P'.hom ≫ s.hom ▷ g ↔ P = P' := by
  subst hs hs'
  exact ⟨fun h ↦ Iso.ext (by simpa using h), fun h ↦ by simp [h]⟩

/-- Equal squares lie over one another. -/
theorem overCell_of_eq {E : Type u₁} [Bicategory.{w₁, v₁} E] {F : Q ⥤ᵖ E} {z w : E} {a b : Q}
    {e : z ⟶ F.obj a} {e' : w ⟶ F.obj b} {u : z ⟶ w} {p : a ⟶ b} {n m : u ≫ e' ≅ e ≫ F.map p}
    (h : n = m) : F.OverCell n m (𝟙 u) (𝟙 p) :=
  h ▸ Pseudofunctor.OverCell.refl n

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  {X X' X'' : HalfBraided (LinearModuleEnd.monoidal k A)}

/-- **The cell over a 1-morphism is the exchange with it.** -/
theorem cellSquare_sharpCell (f : X ⟶ X') (Y : LinearModuleEnd k (evalModule k A)) (m : M) :
    cellSquare k (evalModule k A) (sharpCell f) Y m =
      exchangeSquare Y.1 (TwoHalfBraiding.Hom.hom f) m :=
  core_squareRead (Q := M) (OppEnd.readRight k (evalModule k A) (sharp.map f) Y m)
    (OppEnd.readLeft k (evalModule k A) Y (sharp.map f) m) _

/-- The cell over a 1-morphism reads as the exchange with it. -/
theorem reads_sharpCell (f : X ⟶ X') (Y : LinearModuleEnd k (evalModule k A)) (m : M) :
    Reads (cellApp k (evalModule k A) (sharpCell f Y).hom m)
      (readComp (OppEnd.readRight k (evalModule k A) (sharp.map f) Y m) (Iso.refl _))
      (readComp (Iso.refl _) (OppEnd.readLeft k (evalModule k A) Y (sharp.map f) m))
      (exchangeSquare Y.1 (TwoHalfBraiding.Hom.hom f) m).hom := by
  rw [← cellSquare_sharpCell]
  exact core_readsSquare (Q := M) _ _ (cellIso k (evalModule k A) (sharpCell f Y) m)

/-- **The cells are natural in the module 2-functor.** -/
theorem sharpCell_natural (f : X ⟶ X') :
    CellNatural (sharpBraiding X).squares (sharpBraiding X').squares (sharpCell f) := by
  intro Y Y' φ
  refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
    fun m ↦ ?_))
  let S := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator
  have l : Reads _ _ _ _ := (Reads.whiskerLeft
      (ep := OppEnd.readLeft k (evalModule k A) (sharpObj X) φ m) (reads_sharpCell f Y' m)).comp
    (Reads.pasteNat (n := cellIso k (evalModule k A) (passNat X φ) m)
      (m := cellIso k (evalModule k A) (S.tensorInterchange φ (sharp.map f)) m)
      (N' := (φ.hom.trans.naturality ((sharp.map f).hom.trans.app m)).symm) (reads_passNat X φ m)
      (OppEnd.reads_tensorInterchange k (evalModule k A) φ (sharp.map f) m))
  have r : Reads _ _ _ _ := (Reads.pasteNat
      (n := cellIso k (evalModule k A) (S.tensorInterchange (sharp.map f) φ).symm m)
      (N := (sharp.map f).hom.trans.naturality (φ.hom.trans.app m))
      (m := cellIso k (evalModule k A) (passNat X' φ) m)
      (Reads.inv (η := cellIso k (evalModule k A) (S.tensorInterchange (sharp.map f) φ) m)
        (η' := ((sharp.map f).hom.trans.naturality (φ.hom.trans.app m)).symm)
        (OppEnd.reads_tensorInterchange k (evalModule k A) (sharp.map f) φ m))
      (reads_passNat X' φ m)).comp
    (Reads.whiskerRight (ep := OppEnd.readRight k (evalModule k A) φ (sharpObj X') m)
      (reads_sharpCell f Y m))
  exact (reads_eq_iff l r).2 (actionSquare_exchangeSquare φ.hom (TwoHalfBraiding.Hom.hom f) m)

/-- Passing a composite splits into passing the factors. -/
theorem splitIso_passSplit (X : HalfBraided (LinearModuleEnd.monoidal k A))
    (Y Y' : LinearModuleEnd k (evalModule k A)) (m : M) :
    splitIso k (evalModule k A) (passSplit X Y Y') m = Iso.refl _ :=
  core_passSplitRefl (Q := M) _ _

/-- **The cells are monoidal.** -/
theorem sharpCell_monoidal (f : X ⟶ X') :
    CellMonoidal (sharpBraiding X).monoidality (sharpBraiding X').monoidality (sharpCell f) := by
  refine (cellMonoidal_iff k (evalModule k A) (passSplit X) (passSplit X') (sharpCell f)).2
    fun Y Y' m ↦ ?_
  have h : pasteNat (cellSquare k (evalModule k A) (sharpCell f) Y (Y'.1.obj m))
        (Y.1.toPseudofunctor.mapSquare (cellSquare k (evalModule k A) (sharpCell f) Y' m)) =
      cellSquare k (evalModule k A) (sharpCell f)
        ((OppEnd.monoidal k (evalModule k A)).tensorObj Y Y') m := by
    rw [cellSquare_sharpCell, cellSquare_sharpCell, cellSquare_sharpCell]
    exact (exchangeSquare_composite Y'.1 Y.1 _ m).symm
  exact (core_monoidalRefl_iff (Q := M) (splitIso_passSplit X Y Y' m)
    (splitIso_passSplit X' Y Y' m)).2 h

/-- 2-morphisms of half-braided endofunctors are compatible with the cells. -/
theorem sharpCell_map₂ {f g : X ⟶ X'} (η : f ⟶ g) :
    CellCompatible (sharpCell f) (sharpCell g) (sharp.map₂ η) := by
  refine cellCompatible_of_overCell k (evalModule k A) fun Y m ↦ ?_
  rw [cellSquare_sharpCell, cellSquare_sharpCell]
  exact exchangeSquare_map₂ Y.1 η.1 m

/-- The cells over an identity. -/
theorem sharpCell_id (X : HalfBraided (LinearModuleEnd.monoidal k A)) :
    CellCompatible (sharpCell (𝟙 X)) (idCell (sharpBraiding X).app) (sharp.mapId X).hom :=
  cellCompatible_of_overCell k (evalModule k A) fun Y m ↦
    overCell_of_eq (F := Y.1.toPseudofunctor) ((cellSquare_sharpCell (𝟙 X) Y m).trans
      ((exchangeSquare_id Y.1 X.obj m).trans
        (cellSquare_idCell k (evalModule k A) (sharpBraiding X).app Y m).symm))

/-- The cells over a composite. -/
theorem sharpCell_comp (f : X ⟶ X') (g : X' ⟶ X'') :
    CellCompatible (sharpCell (f ≫ g)) (compCell (sharpCell f) (sharpCell g))
      (sharp.mapComp f g).hom :=
  cellCompatible_of_overCell k (evalModule k A) fun Y m ↦
    overCell_of_eq (F := Y.1.toPseudofunctor) ((cellSquare_sharpCell (f ≫ g) Y m).trans
      ((exchangeSquare_comp Y.1 _ _ m).trans ((congrArg₂ (Y.1.toPseudofunctor.compOver)
        (cellSquare_sharpCell f Y m) (cellSquare_sharpCell g Y m)).symm.trans
          (cellSquare_compCell k (evalModule k A) (sharpCell f) (sharpCell g) Y m).symm)))

end FurtherProofs.EmergentFermions

end
