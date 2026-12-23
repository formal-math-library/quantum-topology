/-
The monoidality cells of a half-braiding of module endofunctors lie in the centre.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.BraidingCompositeCore
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.NaturalSquareTensor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.ReadSquares

/-!
# Monoidality cells in the centre

The monoidality cell of a half-braiding at two half-braided module endofunctors compares the
braiding with their composite and the composite of the two braidings. It is a 2-morphism of the
centre.

* `FurtherProofs.EmergentFermions.monoidality_cellCompatible_oppEnd`
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {D : Type u₂} [Bicategory.{w₂, v₂} D] {F : P ⥤ᵖ D}
  {z w x : D} {X Y Z : P}

/-- 2-cells between the ends of squares, as further readings. -/
theorem ReadsOver.ends {e E E₁ : z ⟶ F.obj X} {e' E' E₁' : w ⟶ F.obj Y} {u u₀ : z ⟶ w}
    {p p₀ : X ⟶ Y} {n : u ≫ e' ≅ e ≫ F.map p} {eu : u ≅ u₀} {ep : p ≅ p₀} {L : e ≅ E} {R : e' ≅ E'}
    {N : u₀ ≫ E' ≅ E ≫ F.map p₀} (h : ReadsOver F n eu ep L R N) (L' : E ≅ E₁) (R' : E' ≅ E₁')
    {K : u₀ ≫ E₁' ≅ E₁ ≫ F.map p₀} (h' : SquareComm N K L'.hom R'.hom) :
    ReadsOver F n eu ep (L ≪≫ L') (R ≪≫ R') K := by
  have hF : F.map₂Iso (Iso.refl p₀) = Iso.refl _ := Iso.ext (F.map₂_id _)
  have h₁ : ReadsOver F N (Iso.refl _) (Iso.refl _) L' R' K := by
    unfold ReadsOver SquareComm at *
    rw [hF]
    simpa [Reads, readComp] using h'.symm
  simpa only [Iso.trans_refl] using h.trans h₁

/-- The reading of a square whose ends are read. -/
theorem core_readsEnds {Q : Type u₁} [Bicategory.{w₁, v₁} Q] {o o' p p' : Q} {χ χ' : o ⟶ o'}
    {ξ ξ' : p ⟶ p'} {e E : o ⟶ p} {e' E₀' E' E₁' : o' ⟶ p'} {n : χ ≫ e' ≅ e ≫ ξ}
    {B : χ ≫ E' ≅ E ≫ ξ} {L : e ≅ E} {R : e' ≅ E₀'} {R' : E₀' ≅ E'} (i : E₁' ≅ E') (t : χ ≅ χ')
    (t' : ξ ≅ ξ') {K : χ' ≫ E₁' ≅ E ≫ ξ'} (hn : SquareComm n B L.hom (R.hom ≫ R'.hom))
    (hB : χ ◁ i.hom ≫ B.hom ≫ E ◁ t'.hom = t.hom ▷ E₁' ≫ K.hom) :
    Reads n.hom (readComp t (R ≪≫ R' ≪≫ i.symm)) (readComp L t') K.hom := by
  unfold SquareComm at hn
  simp only [Reads, readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.symm_hom, Category.assoc, ← whisker_exchange_assoc, ← hB, ← reassoc_of% hn]
  simp

/-- The composite of two squares, with identity squares around it and with one inside. -/
theorem overCell_passTensorCell {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y} {e'' : x ⟶ F.obj Z}
    {f : z ⟶ w} {g : w ⟶ x} {f' : X ⟶ Y} {g' : Y ⟶ Z} (n : f ≫ e' ≅ e ≫ F.map f')
    (m : g ≫ e'' ≅ e' ≫ F.map g') :
    F.OverCell (F.compOver (F.idOver e) (F.compOver (F.compOver n m) (F.idOver e'')))
      (F.compOver n (F.compOver (F.idOver e') m)) (passTensorCell f g) (passTensorCell f' g') :=
  (Pseudofunctor.OverCell.leftUnitor_hom _).comp ((Pseudofunctor.OverCell.rightUnitor_hom _).comp
    (Pseudofunctor.OverCell.whiskerLeft n (Pseudofunctor.OverCell.leftUnitor_inv m)))

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a b c : LinearModuleEnd k A}

/-- **The monoidality cells of a half-braided module endofunctor are 2-morphisms of the centre.** -/
theorem monoidality_cellCompatible_oppEnd (h : TwoHalfBraiding (OppEnd.monoidal k A) a)
    (g : TwoHalfBraiding (OppEnd.monoidal k A) b) (l : TwoHalfBraiding (OppEnd.monoidal k A) c) :
    CellCompatible
      (HigherFusion.compCell (associatorCell (OppEnd.monoidal k A).pentagonator h.app g.app l.app)
        (HigherFusion.compCell
          (braidingCell h.squares h.monoidality (tensorFamily g.app l.app))
          (associatorCell (OppEnd.monoidal k A).pentagonator g.app l.app h.app)))
      (HigherFusion.compCell
        (HigherFusion.tensorCell (braidingCell h.squares h.monoidality g.app) (idCell l.app))
        (HigherFusion.compCell
          (associatorCell (OppEnd.monoidal k A).pentagonator g.app h.app l.app)
          (HigherFusion.tensorCell (idCell g.app) (braidingCell h.squares h.monoidality l.app))))
      (h.monoidality b c).hom := by
  refine cellCompatible_of_overCell k A fun X m => ?_
  rw [cellSquare_compCell, cellSquare_compCell, cellSquare_compCell, cellSquare_compCell]
  let S := tensorAssociator k A
  let ν₁ := (h.app b).hom.trans.naturality ((l.app X).hom.trans.app m)
  let ν₂ := (g.app X).hom.trans.naturality ((h.app c).hom.trans.app m)
  let w₁ := a.1.mapComp (b.1.map ((l.app X).hom.trans.app m)) ((g.app X).hom.trans.app (c.1.obj m))
  let w₂ := b.1.mapComp (c.1.map ((h.app X).hom.trans.app m)) ((l.app X).hom.trans.app (a.1.obj m))
  let w₃ := b.1.mapComp (a.1.map ((l.app X).hom.trans.app m)) ((h.app X).hom.trans.app (c.1.obj m))
  have h₁ := readsOver_associatorCell k A h.app g.app l.app X m
  have h₃ := readsOver_associatorCell k A g.app l.app h.app X m
  have h₅ := readsOver_associatorCell k A g.app h.app l.app X m
  have h₄ := (readsOver_tensorCell_idCell k A (braidingCell h.squares h.monoidality g.app) l.app
    X m).ends (P := M) (D := M)
    (whiskerLeftIso _ (readTensorFamily k A h.app g.app X (c.1.obj m)) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso w₁.symm _)
    (whiskerLeftIso _ (readTensorFamily k A g.app h.app X (c.1.obj m)) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso w₃.symm _)
    (((squareComm_braidingCell k A h g.app X (c.1.obj m)).whiskerLeft ν₁.symm).comp
      (Bicategory.conjSquare_squareComm _ _ _))
  have h₆ := (readsOver_idCell_tensorCell k A g.app (braidingCell h.squares h.monoidality l.app)
    X m).ends (P := M) (D := M)
    (whiskerRightIso (b.1.map₂Iso (readTensorFamily k A h.app l.app X m)) _)
    (whiskerRightIso (b.1.map₂Iso (readTensorFamily k A l.app h.app X m)) _)
    ((SquareComm.map b.1.toPseudofunctor (squareComm_braidingCell k A h l.app X m)).whiskerRight ν₂)
  have hB := core_readsBraidComposite (Q := M) w₁ w₂ w₃
    (splitIso k A (h.monoidality b c) (X.1.obj m))
    (X.1.toPseudofunctor.map₂Iso (splitIso k A (h.monoidality b c) m)) (X.1.mapComp _ _)
    (b.1.toPseudofunctor.map₂Iso (splitIso k A (h.monoidality c X) m) ≪≫ b.1.mapComp _ _)
    (b.1.toPseudofunctor.map₂Iso (splitIso k A (h.monoidality X c) m) ≪≫ b.1.mapComp _ _)
    (splitIso k A (h.monoidality b X) (c.1.obj m)) (splitIso k A (h.monoidality X b) (c.1.obj m))
    (splitIso k A (h.monoidality (S.tensorObj b c) X) m)
    (splitIso k A (h.monoidality b (S.tensorObj c X)) m)
    (splitIso k A (h.monoidality b (S.tensorObj X c)) m)
    (splitIso k A (h.monoidality (S.tensorObj b X) c) m)
    (splitIso k A (h.monoidality (S.tensorObj X b) c) m)
    (splitIso k A (h.monoidality X (S.tensorObj b c)) m)
    (regroupIso k A h.squares b c X m) (regroupIso k A h.squares b X c m)
    (regroupIso k A h.squares X b c m) ν₁ ν₂
    (b.1.toPseudofunctor.mapSquare (natSquare k A h.squares (l.app X) m))
    (natSquare k A h.squares (g.app X) (c.1.obj m)) (leftSquare k A h.squares b (l.app X) m)
    (rightSquare k A h.squares (g.app X) c m) _ (core_mapBraidIso b.1.toPseudofunctor
      (splitIso k A (h.monoidality c X) m) (splitIso k A (h.monoidality X c) m)
      (natSquare k A h.squares (l.app X) m))
    ((cocycle_iff k A h.squares h.monoidality b c X).1 (h.cocycle b c X) m)
    ((cocycle_iff k A h.squares h.monoidality b X c).1 (h.cocycle b X c) m)
    ((cocycle_iff k A h.squares h.monoidality X b c).1 (h.cocycle X b c) m)
    (leftSquare_split k A h b (l.app X) m) (rightSquare_split k A h (g.app X) c m)
  have hn := (squareComm_braidingCell k A h (tensorFamily g.app l.app) X m).comp
    (core_squareComm_braidIso_legs (Q := M) (splitIso k A (h.monoidality (S.tensorObj b c) X) m)
      (splitIso k A (h.monoidality X (S.tensorObj b c)) m)
      (natSquare_tensorFamily k A h g.app l.app X m))
  have h₂ := core_readsEnds (Q := M) (L := readFamilyRight k A h.app g.app l.app X m)
    (R := readTensorFamily k A (tensorFamily g.app l.app) h.app X m)
    (R' := whiskerLeftIso _ (readTensorFamily k A g.app l.app X (a.1.obj m)))
    (whiskerRightIso w₂ _ ≪≫ α_ _ _ _) (splitIso k A (h.monoidality b c) (X.1.obj m))
    (X.1.toPseudofunctor.map₂Iso (splitIso k A (h.monoidality b c) m)) hn
    (K := X.1.toPseudofunctor.compOver _ _) hB
  exact overCell_of_readsOver (P := M) (D := M) (h₁.compOver (P := M) (D := M)
      (ReadsOver.compOver (P := M) (D := M) (F := X.1.toPseudofunctor) h₂ h₃))
    (h₄.compOver (P := M) (D := M) (h₅.compOver (P := M) (D := M) h₆))
    (reads_splitIso k A (h.monoidality b c) (X.1.obj m)) (reads_splitIso k A (h.monoidality b c) m)
    (overCell_passTensorCell (P := M) (D := M) _ _)

end FurtherProofs.EmergentFermions

end
