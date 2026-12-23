/-
Cells between half-braidings of endofunctors, at the objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeFunctor

/-!
# Squares of cells between half-braidings of endofunctors

Let `X` and `Y` be half-braided endofunctors of a module 2-category, and let `p` be a 1-morphism
between them. A cell over `p` at an endofunctor `G` is a square at every object `m`, which compares
`G` on `p` with `p` at `G m`. The cells commute with the half-braidings, or are pasted at a
composite of two endofunctors, if and only if their squares are so at every object.

* `FurtherProofs.EmergentFermions.endSquareAt`: the square of a cell at an object.
* `FurtherProofs.EmergentFermions.cellsCommute_iff_endSquareAt`: naturality.
* `FurtherProofs.EmergentFermions.cellsPaste_iff_endSquareAt`: composites.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  {X Y : HalfBraided (LinearModuleEnd.monoidal k A)} {G G' : LinearModuleEnd k A}

/-- The interchange of composition reads as a naturality square. -/
theorem reads_interchange {F F' : LinearModuleEnd k A} (θ : G ⟶ G') (φ : F ⟶ F') (m : M) :
    Reads (cellApp k A
        ((LinearModuleEnd.monoidal k A).toTensorAssociator.tensorInterchange θ φ).hom m)
      (readComp (OppEnd.readLeft k A F θ m) (OppEnd.readRight k A φ G' m))
      (readComp (OppEnd.readRight k A φ G m) (OppEnd.readLeft k A F' θ m))
      (φ.hom.trans.naturality (θ.hom.trans.app m)).hom := by
  have h := Reads.inv (η := cellIso k A ((OppEnd.tensorAssociator k A).tensorInterchange φ θ) m)
    (η' := (φ.hom.trans.naturality (θ.hom.trans.app m)).symm)
    (OppEnd.reads_tensorInterchange k A φ θ m)
  refine h.of_eq ?_ rfl
  exact congrArg (fun e : _ ≅ _ ↦ cellApp k A e.hom m) ((tensorInterchange_eq
    (S := (LinearModuleEnd.monoidal k A).toTensorAssociator) θ φ).trans
      (tensorInterchange_symm_eq (S := OppEnd.tensorAssociator k A) φ θ).symm)

/-- The inverse interchange of composition reads as an inverse naturality square. -/
theorem reads_interchange_symm {F F' : LinearModuleEnd k A} (θ : G ⟶ G') (φ : F ⟶ F') (m : M) :
    Reads (cellApp k A
        ((LinearModuleEnd.monoidal k A).toTensorAssociator.tensorInterchange φ θ).symm.hom m)
      (readComp (OppEnd.readRight k A θ F m) (OppEnd.readLeft k A G' φ m))
      (readComp (OppEnd.readLeft k A G φ m) (OppEnd.readRight k A θ F' m))
      (θ.hom.trans.naturality (φ.hom.trans.app m)).symm.hom := by
  refine (OppEnd.reads_tensorInterchange k A θ φ m).of_eq ?_ rfl
  exact congrArg (fun e : _ ≅ _ ↦ cellApp k A e.hom m) ((tensorInterchange_symm_eq
    (S := (LinearModuleEnd.monoidal k A).toTensorAssociator) φ θ).trans
      (tensorInterchange_eq (S := OppEnd.tensorAssociator k A) θ φ).symm)

variable {p : X.obj ⟶ Y.obj}

/-- The square of a cell between half-braidings, at an object. -/
def endSquareAt (γ : CellAt X.braiding.app Y.braiding.app p G) (m : M) :
    G.1.map (p.hom.trans.app m) ≫ sharpApp Y G m ≅
      sharpApp X G m ≫ p.hom.trans.app (G.1.obj m) :=
  whiskerRightIso (OppEnd.readLeft k A G p m).symm _ ≪≫ cellIso k A γ m ≪≫
    whiskerLeftIso _ (OppEnd.readRight k A p G m)

/-- The cell reads as its square. -/
theorem reads_endSquareAt (γ : CellAt X.braiding.app Y.braiding.app p G) (m : M) :
    Reads (cellApp k A γ.hom m) (readComp (OppEnd.readLeft k A G p m) (Iso.refl _))
      (readComp (Iso.refl _) (OppEnd.readRight k A p G m)) (endSquareAt γ m).hom :=
  core_readsSquare (Q := M) _ _ (cellIso k A γ m)

/-- Cells commute with a naturality square if and only if they do at the objects. -/
theorem cellsCommute_iff_endSquareAt (θ : G ⟶ G') (γ : CellAt X.braiding.app Y.braiding.app p G)
    (γ' : CellAt X.braiding.app Y.braiding.app p G') :
    CellsCommute X.braiding.squares Y.braiding.squares θ γ γ' ↔ ∀ m : M, SquareComm
      (pasteNat (θ.hom.trans.naturality (p.hom.trans.app m)).symm (sharpSquare Y θ m))
      (pasteNat (sharpSquare X θ m) (p.hom.trans.naturality (θ.hom.trans.app m)))
      (endSquareAt γ m).hom (endSquareAt γ' m).hom := by
  let S := (LinearModuleEnd.monoidal k A).toTensorAssociator
  have hs (X : HalfBraided (LinearModuleEnd.monoidal k A)) (m : M) :
      Reads (cellApp k A (X.braiding.squares θ).hom m)
        (readComp (OppEnd.readRight k A θ X.obj m) (Iso.refl _))
        (readComp (Iso.refl _) (OppEnd.readLeft k A X.obj θ m)) (sharpSquare X θ m).hom :=
    core_readsSquare (Q := M) _ _ (cellIso k A (X.braiding.squares θ) m)
  have key (m : M) : cellApp k A (S.tensorHom (𝟙 X.obj) θ ◁ γ'.hom ≫
        (pasteNat (X.braiding.squares θ) (S.tensorInterchange θ p)).hom) m =
      cellApp k A ((pasteNat (S.tensorInterchange p θ).symm (Y.braiding.squares θ)).hom ≫
        γ.hom ▷ S.tensorHom θ (𝟙 Y.obj)) m ↔ SquareComm
      (pasteNat (θ.hom.trans.naturality (p.hom.trans.app m)).symm (sharpSquare Y θ m))
      (pasteNat (sharpSquare X θ m) (p.hom.trans.naturality (θ.hom.trans.app m)))
      (endSquareAt γ m).hom (endSquareAt γ' m).hom := by
    have l : Reads _ _ _ _ := (Reads.whiskerLeft (ep := OppEnd.readRight k A θ X.obj m)
      (reads_endSquareAt γ' m)).comp
      (Reads.pasteNat (n := cellIso k A (X.braiding.squares θ) m)
        (m := cellIso k A (S.tensorInterchange θ p) m)
        (N' := p.hom.trans.naturality (θ.hom.trans.app m)) (hs X m) (reads_interchange θ p m))
    have r : Reads _ _ _ _ := (Reads.pasteNat (n := cellIso k A (S.tensorInterchange p θ).symm m)
        (N := (θ.hom.trans.naturality (p.hom.trans.app m)).symm)
        (m := cellIso k A (Y.braiding.squares θ) m) (reads_interchange_symm θ p m) (hs Y m)).comp
      (Reads.whiskerRight (ep := OppEnd.readLeft k A Y.obj θ m) (reads_endSquareAt γ m))
    exact reads_eq_iff l r
  exact ⟨fun H m ↦ (key m).1 (congrArg (fun η ↦ cellApp k A η m) H),
    fun H ↦ InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
      fun m ↦ (key m).2 (H m)))⟩

/-- Cells are pasted if and only if they are at the objects. -/
theorem cellsPaste_iff_endSquareAt {G H : LinearModuleEnd k A}
    (γ : CellAt X.braiding.app Y.braiding.app p G) (δ : CellAt X.braiding.app Y.braiding.app p H)
    (ε : CellAt X.braiding.app Y.braiding.app p ((LinearModuleEnd.monoidal k A).tensorObj G H)) :
    CellsPaste X.braiding.monoidality Y.braiding.monoidality γ δ ε ↔ ∀ m : M,
      H.1.map (G.1.map (p.hom.trans.app m)) ◁ (sharpSplit Y G H m).hom ≫
          (pasteNat (H.1.toPseudofunctor.mapSquare (endSquareAt γ m))
            (endSquareAt δ (G.1.obj m))).hom =
        (endSquareAt ε m).hom ≫
          (sharpSplit X G H m).hom ▷ p.hom.trans.app (H.1.obj (G.1.obj m)) := by
  let S := (LinearModuleEnd.monoidal k A).toTensorAssociator
  have key (m : M) : cellApp k A (S.tensorHom (S.tensorHom p (𝟙 G)) (𝟙 H) ◁
          (Y.braiding.monoidality G H).hom ≫
        (pasteNat (S.tensorNat γ (idNat (𝟙 H)))
          (pasteNat (S.assocNat (𝟙 G) p (𝟙 H)) (S.tensorNat (idNat (𝟙 G)) δ))).hom) m =
      cellApp k A ((pasteNat (S.assocNat p (𝟙 G) (𝟙 H))
          (pasteNat (whiskerRightIso (S.tensorHomIso (Iso.refl p) (S.tensorIdIso G H)) _ ≪≫ ε ≪≫
            whiskerLeftIso _ (S.tensorHomIso (S.tensorIdIso G H).symm (Iso.refl p)))
            (S.assocNat (𝟙 G) (𝟙 H) p))).hom ≫
        (X.braiding.monoidality G H).hom ▷ S.tensorHom (𝟙 G) (S.tensorHom (𝟙 H) p)) m ↔
      H.1.map (G.1.map (p.hom.trans.app m)) ◁ (sharpSplit Y G H m).hom ≫
          (pasteNat (H.1.toPseudofunctor.mapSquare (endSquareAt γ m))
            (endSquareAt δ (G.1.obj m))).hom =
        (endSquareAt ε m).hom ≫
          (sharpSplit X G H m).hom ▷ p.hom.trans.app (H.1.obj (G.1.obj m)) := by
    have lA : Reads _ _ _ _ := core_readsFurther (OppEnd.reads_tensorNat_left k A H γ m)
      (core_mapSquareFurther H.1.toPseudofunctor (n := cellIso k A γ m) (reads_endSquareAt γ m))
    rw [← idNat_id_eq_refl] at lA
    have lC : Reads _ _ _ _ := core_readsFurther (OppEnd.reads_tensorNat_right k A δ G m)
      (reads_endSquareAt δ (G.1.obj m))
    rw [← idNat_id_eq_refl] at lC
    have l : Reads _ _ _ _ := (Reads.whiskerLeft
        (ep := OppEnd.readLeft k A H (S.tensorHom p (𝟙 G)) m ≪≫
          H.1.toPseudofunctor.map₂Iso (OppEnd.readLeft k A G p m)) (reads_sharpSplit Y G H m)).comp
      (Reads.pasteNat (n := cellIso k A (S.tensorNat γ (idNat (𝟙 H))) m) lA
        (Reads.pasteNat (n := cellIso k A (S.assocNat (𝟙 G) p (𝟙 H)) m)
          (m := cellIso k A (S.tensorNat (idNat (𝟙 G)) δ) m) (N := idNat _)
          (reads_endAssocNat_middle k A G p H m) lC))
    have t₁ := core_readsSelf (cellIso k A (S.tensorHomIso (Iso.refl p) (S.tensorIdIso G H)) m)
      (OppEnd.readLeft k A (S.tensorObj G H) p m)
    have t₂ := core_readsSelf_inv (cellIso k A (S.tensorHomIso (S.tensorIdIso G H) (Iso.refl p)) m)
      (OppEnd.readRight k A p (S.tensorObj G H) m)
    have rB : Reads _ _ _ _ := Reads.sandwich t₁ (core_readsCell (Q := M)
      (OppEnd.readLeft k A (S.tensorObj G H) p m) (OppEnd.readRight k A p (S.tensorObj G H) m)
      (cellIso k A ε m) (sharpSplit X G H m) (sharpSplit Y G H m)) t₂
    have r : Reads _ _ _ _ := (Reads.pasteNat
        (n := cellIso k A (S.assocNat p (𝟙 G) (𝟙 H)) m) (N := idNat _)
        (reads_endAssocNat_left k A p G H m)
        (Reads.pasteNat (n := cellIso k A (whiskerRightIso (S.tensorHomIso (Iso.refl p)
            (S.tensorIdIso G H)) _ ≪≫ ε ≪≫ whiskerLeftIso _
              (S.tensorHomIso (S.tensorIdIso G H).symm (Iso.refl p))) m)
          (m := cellIso k A (S.assocNat (𝟙 G) (𝟙 H) p) m) (N' := idNat _) rB
          (reads_endAssocNat_right k A G H p m))).comp
      (Reads.whiskerRight (reads_sharpSplit X G H m))
    exact (reads_eq_iff l r).trans ((core_cellMonoidal_iff _ _ _).trans (core_conj_eq_iff _ _ _ _))
  exact ⟨fun H m ↦ (key m).1 (congrArg (fun η ↦ cellApp k A η m) H),
    fun H ↦ InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
      fun m ↦ (key m).2 (H m)))⟩

end FurtherProofs.EmergentFermions

end
