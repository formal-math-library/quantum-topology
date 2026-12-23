/-
The braiding of half-braided module endofunctors is monoidal.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.BraidingSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.BraidingMonoidalCore
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CocycleIff
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.NaturalSquareSplit

/-!
# The braiding of half-braided module endofunctors is monoidal

* `FurtherProofs.EmergentFermions.braidingCell_cellMonoidal_oppEnd`
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

/-- A cell that reads as the square of a braiding. -/
theorem core_squareComm_braidIso {Q : Type u₁} [Bicategory.{w₁, v₁} Q] {o o₁ o₂ o₃ o₄ o₅ : Q}
    {β : o ⟶ o₁} {p : o₁ ⟶ o₂} {u u' : o₂ ⟶ o₃} {c c' : o ⟶ o₄} {r : o₄ ⟶ o₅} {β' : o₅ ⟶ o₃}
    {H : o ⟶ o₂} {H' : o₄ ⟶ o₃} {T : o ⟶ o₅} {T' : o₁ ⟶ o₃} (s : H ≅ β ≫ p) (s' : H' ≅ r ≫ β')
    (l : c' ≅ c) (l' : u' ≅ u) (N : c' ≫ H' ≅ H ≫ u') (t : T ≅ c ≫ r) (t' : T' ≅ p ≫ u)
    (γ : β ≫ T' ≅ T ≫ β')
    (h : whiskerLeftIso β t'.symm ≪≫ γ ≪≫ whiskerRightIso t β' =
      (α_ _ _ _).symm ≪≫ whiskerRightIso s.symm u ≪≫ whiskerLeftIso H l'.symm ≪≫ N.symm ≪≫
        readComp l s' ≪≫ (α_ _ _ _).symm) :
    SquareComm γ (braidIso s s' (whiskerRightIso l.symm H' ≪≫ N ≪≫ whiskerLeftIso H l')) t.hom
      t'.hom := by
  have e : braidIso s s' (whiskerRightIso l.symm H' ≪≫ N ≪≫ whiskerLeftIso H l') =
      whiskerLeftIso β t'.symm ≪≫ γ ≪≫ whiskerRightIso t β' := by
    rw [h]
    ext
    simp [readComp]
  rw [e]
  simp [SquareComm]

/-- Commuting 2-cells between the ends of squares, with a commuting isomorphism cancelled. -/
theorem core_squareComm_cancel {Q : Type u₁} [Bicategory.{w₁, v₁} Q] {o p q r : Q} {u : o ⟶ p}
    {v : q ⟶ r} {x y z : o ⟶ q} {x' y' z' : p ⟶ r} {n : u ≫ x' ≅ x ≫ v} {m : u ≫ y' ≅ y ≫ v}
    {l : u ≫ z' ≅ z ≫ v} {s : x ⟶ y} {s' : x' ⟶ y'} {σ : x ⟶ z} {σ' : x' ⟶ z'} (t : y ≅ z)
    (t' : y' ≅ z') (h : SquareComm n l σ σ') (h' : SquareComm m l t.hom t'.hom)
    (e : s ≫ t.hom = σ) (e' : s' ≫ t'.hom = σ') : SquareComm n m s s' := by
  have h₁ := h.comp (h'.inv t t')
  rwa [← e, ← e', Category.assoc, Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id, Category.comp_id,
    Category.comp_id] at h₁

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a b : LinearModuleEnd k A} (h : TwoHalfBraiding (OppEnd.monoidal k A) a)

/-- The cell of a braiding at an object, against the square of a braiding. -/
theorem squareComm_braidingCell (l : BraidFamily (OppEnd.monoidal k A).toTensorAssociator b)
    (X : LinearModuleEnd k A) (m : M) :
    SquareComm (cellSquare k A (braidingCell h.squares h.monoidality l) X m)
      (braidIso (splitIso k A (h.monoidality b X) m) (splitIso k A (h.monoidality X b) m)
        (natSquare k A h.squares (l X) m))
      (readTensorFamily k A h.app l X m).hom (readTensorFamily k A l h.app X m).hom :=
  core_squareComm_braidIso (Q := M) _ _ _ _ _ _ _ _
    (cellSquare_braidingCell k A h.squares h.monoidality l X m)

/-- **The braiding of two half-braided module endofunctors is monoidal.** -/
theorem braidingCell_cellMonoidal_oppEnd (g : TwoHalfBraiding (OppEnd.monoidal k A) b) :
    CellMonoidal (tensorMonoidality (OppEnd.monoidal k A).pentagonator h.monoidality g.monoidality)
      (tensorMonoidality (OppEnd.monoidal k A).pentagonator g.monoidality h.monoidality)
      (braidingCell h.squares h.monoidality g.app) := by
  refine (cellMonoidal_iff k A _ _ _).2 fun X Y m => ?_
  have hX := squareComm_braidingCell k A h g.app X (Y.1.obj m)
  have hY := squareComm_braidingCell k A h g.app Y m
  have hXY := squareComm_braidingCell k A h g.app ((OppEnd.monoidal k A).tensorObj X Y) m
  have hP := (hX.whiskerRight (X.1.toPseudofunctor.mapSquare (cellSquare k A
    (braidingCell h.squares h.monoidality g.app) Y m))).comp
      ((SquareComm.map X.1.toPseudofunctor hY).whiskerLeft _)
  let S := tensorAssociator k A
  have hS := core_braidIso_pasteNat (Q := M)
    (splitIso k A (h.monoidality b X) (Y.1.obj m)) (splitIso k A (h.monoidality X b) (Y.1.obj m))
    (X.1.toPseudofunctor.map₂Iso (splitIso k A (h.monoidality b Y) m) ≪≫ X.1.mapComp _ _)
    (X.1.toPseudofunctor.map₂Iso (splitIso k A (h.monoidality Y b) m) ≪≫ X.1.mapComp _ _)
    (splitIso k A (h.monoidality b (S.tensorObj X Y)) m)
    (splitIso k A (h.monoidality (S.tensorObj X Y) b) m)
    (b.1.toPseudofunctor.map₂Iso (splitIso k A (h.monoidality X Y) m) ≪≫ b.1.mapComp _ _)
    (splitIso k A (g.monoidality X Y) (a.1.obj m))
    (a.1.toPseudofunctor.map₂Iso (splitIso k A (g.monoidality X Y) m) ≪≫ a.1.mapComp _ _)
    (splitIso k A (h.monoidality X Y) (b.1.obj m))
    (readMiddle k A g.app h.app X Y m) (readMiddle k A h.app g.app X Y m)
    (natSquare k A h.squares (g.app X) (Y.1.obj m))
    (X.1.toPseudofunctor.mapSquare (natSquare k A h.squares (g.app Y) m))
    (natSquare k A h.squares (g.app (S.tensorObj X Y)) m) (X.1.mapComp _ _) (X.1.mapComp _ _)
    _ (core_mapBraidIso X.1.toPseudofunctor (splitIso k A (h.monoidality b Y) m)
      (splitIso k A (h.monoidality Y b) m) (natSquare k A h.squares (g.app Y) m))
    (core_braidMonoidal _ _ _ _ (splitIso k A (h.monoidality (S.tensorObj b X) Y) m) _
      (splitIso k A (h.monoidality (S.tensorObj X b) Y) m)
      (splitIso k A (h.monoidality X (S.tensorObj b Y)) m)
      (splitIso k A (h.monoidality X (S.tensorObj Y b)) m) _
      (regroupIso k A h.squares b X Y m) (regroupIso k A h.squares X b Y m)
      (regroupIso k A h.squares X Y b m) _ _ _ _ _ _ _ _ _
      (rightSquare k A h.squares (g.app X) Y m) (leftSquare k A h.squares X (g.app Y) m)
      ((cocycle_iff k A h.squares h.monoidality b X Y).1 (h.cocycle b X Y) m)
      ((cocycle_iff k A h.squares h.monoidality X b Y).1 (h.cocycle X b Y) m)
      ((cocycle_iff k A h.squares h.monoidality X Y b).1 (h.cocycle X Y b) m)
      (natSquare_split k A h g.monoidality X Y m)
      (rightSquare_split k A h (g.app X) Y m) (leftSquare_split k A h X (g.app Y) m))
  exact core_squareComm_cancel (Q := M) (readComp (readTensorFamily k A h.app g.app X (Y.1.obj m))
      (X.1.toPseudofunctor.map₂Iso (readTensorFamily k A h.app g.app Y m)))
    (readComp (readTensorFamily k A g.app h.app X (Y.1.obj m))
      (X.1.toPseudofunctor.map₂Iso (readTensorFamily k A g.app h.app Y m)))
    (hXY.comp hS) hP
    (congrArg Iso.hom (splitIso_tensorMonoidality k A h.monoidality g.monoidality X Y m))
    (congrArg Iso.hom (splitIso_tensorMonoidality k A g.monoidality h.monoidality X Y m))

end FurtherProofs.EmergentFermions

end
