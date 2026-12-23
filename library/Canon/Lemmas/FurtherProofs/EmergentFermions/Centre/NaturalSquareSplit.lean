/-
Naturality squares of half-braidings at tensored 1-morphisms, split into factors.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.Interchange
import Canon.Lemmas.HigherFusion.FusionTwo.HalfBraidingNatural.BraidingCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CellMonoidalIff
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.NaturalSquare

/-!
# Naturality squares at tensored 1-morphisms

The monoidality cells of a half-braiding are natural. At an object this says that the naturality
square at `u ⊗ 𝟙` or at `𝟙 ⊗ u`, between half-braidings split into two factors, is pasted from the
square at `u` and from a naturality square of a module functor.

* `FurtherProofs.EmergentFermions.rightSquare_split`: the square at `u ⊗ 𝟙`.
* `FurtherProofs.EmergentFermions.leftSquare_split`: the square at `𝟙 ⊗ u`.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {o p q r : Q}

/-- The reading of a square that commutes with a read one. -/
theorem core_readsAlong {u u₂ u₃ : o ⟶ p} {v v₂ v₃ : q ⟶ r} {x x₃ : o ⟶ q} {x' x₃' : p ⟶ r}
    {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂} (s : u ≅ u₂) (t : v ≅ v₂) {eu : u₂ ≅ u₃}
    {ev : v₂ ≅ v₃} {ex : x ≅ x₃} {ex' : x' ≅ x₃'} {η : u₃ ≫ x₃' ⟶ x₃ ≫ v₃}
    (hl : LegsComm n m s.hom t.hom) (h : Reads m.hom (readComp eu ex') (readComp ex ev) η) :
    Reads n.hom (readComp (s ≪≫ eu) ex') (readComp ex (t ≪≫ ev)) η := by
  unfold Reads at h ⊢
  unfold LegsComm at hl
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc] at h ⊢
  rw [← whisker_exchange_assoc, ← reassoc_of% hl, h]

/-- A square read along its legs reads, along isomorphisms of its ends, as its conjugate. -/
theorem core_readsConjSquare {u u₂ : o ⟶ p} {v v₂ : q ⟶ r} {x x₂ : o ⟶ q} {x' x₂' : p ⟶ r}
    {n : u ≫ x' ≅ x ≫ v} {N : u₂ ≫ x' ≅ x ≫ v₂} {eu : u ≅ u₂} {ev : v ≅ v₂} (s : x ≅ x₂)
    (s' : x' ≅ x₂')
    (h : Reads n.hom (readComp eu (Iso.refl _)) (readComp (Iso.refl _) ev) N.hom) :
    Reads n.hom (readComp eu s') (readComp s ev)
      (whiskerLeftIso u₂ s'.symm ≪≫ N ≪≫ whiskerRightIso s v₂).hom := by
  unfold Reads at h ⊢
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, Iso.symm_hom,
    Category.assoc, whiskerLeft_hom_inv_assoc] at h ⊢
  rw [← whisker_exchange, reassoc_of% h]

end Plain

/-- The naturality square of a half-braiding at an identity. -/
theorem legsComm_squares_id {B : Type u₂} [Bicategory.{w₂, v₂} B] {C : MonoidalBicategory B}
    {a : B} (h : TwoHalfBraiding C a) (c : B) :
    LegsComm (h.squares (𝟙 c)) (idNat (h.app c)).symm (C.tensorIdIso a c).hom
      (C.tensorIdIso c a).hom := by
  have e₁ : ((tensorLeftBy C.toTensorAssociator a).mapId c).hom = (C.tensorIdIso a c).hom :=
    (congrArg (· ≫ (C.tensorIdIso a c).hom) (C.tensor.map₂_id _)).trans (Category.id_comp _)
  have e₂ : ((tensorRightBy C.toTensorAssociator a).mapId c).hom = (C.tensorIdIso c a).hom :=
    (congrArg (· ≫ (C.tensorIdIso c a).hom) (C.tensor.map₂_id _)).trans (Category.id_comp _)
  exact (legsComm_naturality_id h.braid c).of_eq e₁ e₂

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a : LinearModuleEnd k A} (h : TwoHalfBraiding (OppEnd.monoidal k A) a)

/-- **The naturality square at `u ⊗ 𝟙`**, against the split half-braidings. -/
theorem rightSquare_split {X X' : LinearModuleEnd k A} (u : X ⟶ X') (Y : LinearModuleEnd k A)
    (m : M) :
    SquareComm (rightSquare k A h.squares u Y m)
      (CategoryTheory.Bicategory.pasteNat (natSquare k A h.squares u (Y.1.obj m))
        (u.hom.trans.naturality ((h.app Y).hom.trans.app m)).symm)
      (splitIso k A (h.monoidality X Y) m).hom (splitIso k A (h.monoidality X' Y) m).hom := by
  let S := tensorAssociator k A
  have lA : Reads _ _ _ _ := core_readsFurther (reads_tensorNat_right k A (h.squares u) Y m)
    (core_readsSquare (Q := M) (readLeft k A a u (Y.1.obj m)) (readRight k A u a (Y.1.obj m))
      (cellIso k A (h.squares u) (Y.1.obj m)))
  rw [← idNat_id_eq_refl] at lA
  have lC : Reads _ _ _ _ := core_readsAlong (Q := M)
    (n := cellIso k A (S.tensorNat (idNat u) (h.squares (𝟙 Y))) m)
    (m := cellIso k A (S.tensorInterchange u (h.app Y)) m)
    (cellIso k A (S.tensorHomIso (Iso.refl u) (S.tensorIdIso a Y)) m)
    (cellIso k A (S.tensorHomIso (Iso.refl u) (S.tensorIdIso Y a)) m)
    (congrArg (fun z => cellApp k A z m) (legsComm_interchange' (h.app Y) u _ _
      (legsComm_squares_id h Y)))
    (reads_tensorInterchange k A u (h.app Y) m)
  have l : Reads _ _ _ _ := (Reads.whiskerLeft (ep := readRight k A (S.tensorHom (𝟙 a) u) Y m ≪≫
      readLeft k A a u (Y.1.obj m)) (reads_splitIso k A (h.monoidality X' Y) m)).comp
    (Reads.pasteNat (n := cellIso k A (S.tensorNat (h.squares u) (idNat (𝟙 Y))) m) lA
      (Reads.pasteNat (n := cellIso k A (S.assocNat u (𝟙 a) (𝟙 Y)) m)
        (m := cellIso k A (S.tensorNat (idNat u) (h.squares (𝟙 Y))) m) (N := idNat _)
        (N' := (u.hom.trans.naturality ((h.app Y).hom.trans.app m)).symm)
        (reads_assocNat_right k A u a Y m) lC))
  have rB : Reads _ _ _ _ := core_readsConjSquare (Q := M) (splitIso k A (h.monoidality X Y) m)
    (splitIso k A (h.monoidality X' Y) m) (core_readsFurther (core_readsSquare (Q := M)
      (readLeft k A a (S.tensorHom u (𝟙 Y)) m) (readRight k A (S.tensorHom u (𝟙 Y)) a m)
      (cellIso k A (h.squares (S.tensorHom u (𝟙 Y))) m)) (core_readsSquare (Q := M)
        (a.1.toPseudofunctor.map₂Iso (readRight k A u Y m)) (readRight k A u Y (a.1.obj m))
        (natSquare k A h.squares (S.tensorHom u (𝟙 Y)) m)))
  have r : Reads _ _ _ _ := (Reads.pasteNat
      (n := cellIso k A (S.assocNat (𝟙 a) u (𝟙 Y)) m) (N := idNat _)
      (reads_assocNat_middle k A a u Y m)
      (Reads.pasteNat (n := cellIso k A (h.squares (S.tensorHom u (𝟙 Y))) m)
        (m := cellIso k A (S.assocNat u (𝟙 Y) (𝟙 a)) m) (N' := idNat _) rB
        (reads_assocNat_right k A u Y a m))).comp
    (Reads.whiskerRight (reads_splitIso k A (h.monoidality X Y) m))
  exact (((reads_eq_iff l r).trans ((core_cellMonoidal_iff _ _ _).trans
    (core_conj_eq_iff _ _ _ _))).1
      (congrArg (fun z => cellApp k A z m) (h.monoidality_naturality u (𝟙 Y))))

/-- **The naturality square at `𝟙 ⊗ u`**, against the split half-braidings. -/
theorem leftSquare_split (X : LinearModuleEnd k A) {Y Y' : LinearModuleEnd k A} (u : Y ⟶ Y')
    (m : M) :
    SquareComm (leftSquare k A h.squares X u m)
      (CategoryTheory.Bicategory.pasteNat
        ((h.app X).hom.trans.naturality (u.hom.trans.app m))
        (X.1.toPseudofunctor.mapSquare (natSquare k A h.squares u m)))
      (splitIso k A (h.monoidality X Y) m).hom (splitIso k A (h.monoidality X Y') m).hom := by
  let S := tensorAssociator k A
  have lA : Reads _ _ _ _ := core_readsAlong (Q := M)
    (n := cellIso k A (S.tensorNat (h.squares (𝟙 X)) (idNat u)) m)
    (m := (cellIso k A (S.tensorInterchange (h.app X) u) m).symm)
    (cellIso k A (S.tensorHomIso (S.tensorIdIso a X) (Iso.refl u)) m)
    (cellIso k A (S.tensorHomIso (S.tensorIdIso X a) (Iso.refl u)) m)
    (congrArg (fun z => cellApp k A z m) (legsComm_interchange (h.app X) u _ _
      (legsComm_squares_id h X)))
    (Reads.inv (η := cellIso k A (S.tensorInterchange (h.app X) u) m)
      (η' := ((h.app X).hom.trans.naturality (u.hom.trans.app m)).symm)
      (reads_tensorInterchange k A (h.app X) u m))
  have lC : Reads _ _ _ _ := core_readsFurther (reads_tensorNat_left k A X (h.squares u) m)
    (core_mapSquareFurther X.1.toPseudofunctor (n := cellIso k A (h.squares u) m)
      (core_readsSquare (Q := M) (readLeft k A a u m) (readRight k A u a m)
        (cellIso k A (h.squares u) m)))
  rw [← idNat_id_eq_refl] at lC
  have l : Reads _ _ _ _ := (Reads.whiskerLeft (ep := readLeftPair k A a X u m)
      (reads_splitIso k A (h.monoidality X Y') m)).comp
    (Reads.pasteNat (n := cellIso k A (S.tensorNat (h.squares (𝟙 X)) (idNat u)) m)
      (N := (h.app X).hom.trans.naturality (u.hom.trans.app m)) lA
      (Reads.pasteNat (n := cellIso k A (S.assocNat (𝟙 X) (𝟙 a) u) m)
        (m := cellIso k A (S.tensorNat (idNat (𝟙 X)) (h.squares u)) m) (N := idNat _)
        (reads_assocNat_left k A X a u m) lC))
  have rB : Reads _ _ _ _ := core_readsConjSquare (Q := M) (splitIso k A (h.monoidality X Y) m)
    (splitIso k A (h.monoidality X Y') m) (core_readsFurther (core_readsSquare (Q := M)
      (readLeft k A a (S.tensorHom (𝟙 X) u) m) (readRight k A (S.tensorHom (𝟙 X) u) a m)
      (cellIso k A (h.squares (S.tensorHom (𝟙 X) u)) m)) (core_readsSquare (Q := M)
        (a.1.toPseudofunctor.map₂Iso (readLeft k A X u m)) (readLeft k A X u (a.1.obj m))
        (natSquare k A h.squares (S.tensorHom (𝟙 X) u) m)))
  have r : Reads _ _ _ _ := (Reads.pasteNat
      (n := cellIso k A (S.assocNat (𝟙 a) (𝟙 X) u) m) (N := idNat _)
      (reads_assocNat_left k A a X u m)
      (Reads.pasteNat (n := cellIso k A (h.squares (S.tensorHom (𝟙 X) u)) m)
        (m := cellIso k A (S.assocNat (𝟙 X) u (𝟙 a)) m) (N' := idNat _) rB
        (reads_assocNat_middle k A X u a m))).comp
    (Reads.whiskerRight (reads_splitIso k A (h.monoidality X Y) m))
  exact (((reads_eq_iff l r).trans ((core_cellMonoidal_iff _ _ _).trans
    (core_conj_eq_iff _ _ _ _))).1
      (congrArg (fun z => cellApp k A z m) (h.monoidality_naturality (𝟙 X) u)))

end FurtherProofs.EmergentFermions

end
