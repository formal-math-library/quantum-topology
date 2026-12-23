/-
The braiding of a tensor product of half-braided module endofunctors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.BraidingTensorCore
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.InverseCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.InverseSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.MonoidalityCompatible
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.RegroupTensor

/-!
# The braiding of a tensor product

The braiding of a tensor product of two half-braided module endofunctors with a third one is
composed of the two braidings and of associators, also as a cell of the centre.

* `FurtherProofs.EmergentFermions.squareComm_natSquare_tensorFamily`: the naturality squares of a
  composite half-braiding.
* `FurtherProofs.EmergentFermions.braidingCell_composite_oppEnd`
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {D : Type u₂} [Bicategory.{w₂, v₂} D] {F : P ⥤ᵖ D}
  {z w x : D} {X Y Z : P}

/-- Identity squares around two squares. -/
theorem overCell_dropIdentities {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y} {e'' : x ⟶ F.obj Z}
    {f : z ⟶ w} {g : w ⟶ x} {f' : X ⟶ Y} {g' : Y ⟶ Z} (n : f ≫ e' ≅ e ≫ F.map f')
    (m : g ≫ e'' ≅ e' ≫ F.map g') :
    F.OverCell (F.compOver (F.idOver e) (F.compOver n (F.compOver (F.idOver e')
      (F.compOver m (F.idOver e''))))) (F.compOver n m)
      (λ_ (f ≫ 𝟙 w ≫ g ≫ 𝟙 x) ≪≫ whiskerLeftIso f (λ_ (g ≫ 𝟙 x) ≪≫ ρ_ g)).hom
      (λ_ (f' ≫ 𝟙 Y ≫ g' ≫ 𝟙 Z) ≪≫ whiskerLeftIso f' (λ_ (g' ≫ 𝟙 Z) ≪≫ ρ_ g')).hom :=
  (Pseudofunctor.OverCell.leftUnitor_hom _).comp (Pseudofunctor.OverCell.whiskerLeft n
    ((Pseudofunctor.OverCell.leftUnitor_hom _).comp (Pseudofunctor.OverCell.rightUnitor_hom m)))

/-- A read square commutes with the readings of its ends. -/
theorem core_squareComm_of_readsRefl {o o' p p' : D} {u u₀ : o ⟶ p} {v v₀ : o' ⟶ p'} {e E : o ⟶ o'}
    {e' E' : p ⟶ p'} {n : u ≫ e' ≅ e ≫ v} {N : u₀ ≫ E' ≅ E ≫ v₀} (l : u ≅ u₀) (d : v ≅ v₀)
    {R : e ≅ E} {R' : e' ≅ E'} {i : E ≅ E} {i' : E' ≅ E'}
    (h : Reads n.hom (readComp l (R' ≪≫ i')) (readComp (R ≪≫ i) d) N.hom) (hi : i = Iso.refl _)
    (hi' : i' = Iso.refl _) :
    SquareComm (whiskerRightIso l.symm e' ≪≫ n ≪≫ whiskerLeftIso e d) N R.hom R'.hom := by
  subst hi hi'
  simp only [Reads, readComp, Iso.trans_refl, Iso.trans_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc, ← whisker_exchange] at h
  simp [SquareComm, h, ← whisker_exchange_assoc]

end Plain

/-- A reading that is read further, against the reading itself. -/
theorem core_reads_further {Q : Type u₁} [Bicategory.{w₁, v₁} Q] {o p : Q} {u v w : o ⟶ p}
    (e : u ≅ v) (d : v ≅ w) {t : u ⟶ u} (ht : t = 𝟙 u) : Reads t (e ≪≫ d) e d.inv := by
  subst ht
  simp [Reads]

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a b c : LinearModuleEnd k A}

/-- The naturality squares of a composite half-braiding. -/
theorem squareComm_natSquare_tensorFamily
    {h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator a}
    {g : BraidFamily (OppEnd.monoidal k A).toTensorAssociator b}
    (n : FamilySquares (OppEnd.monoidal k A).toTensorAssociator h)
    (n' : FamilySquares (OppEnd.monoidal k A).toTensorAssociator g) {Z Z' : LinearModuleEnd k A}
    (u : Z ⟶ Z') (m : M) :
    SquareComm (natSquare k A (tensorFamilySquares n n') u m)
      (CategoryTheory.Bicategory.pasteNat (a.1.toPseudofunctor.mapSquare (natSquare k A n' u m))
        (natSquare k A n u (b.1.obj m)))
      (readTensorFamily k A h g Z m).hom (readTensorFamily k A h g Z' m).hom := by
  have h₀ := reads_tensorFamilySquares k A n n' u m (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (core_readsConjugate (Q := M) (readLeft k A b u m) (readRight k A u b m)
      (cellIso k A (n' u) m))
    (core_readsConjugate (Q := M) (readLeft k A a u (b.1.obj m)) (readRight k A u a (b.1.obj m))
      (cellIso k A (n u) (b.1.obj m)))
  exact core_squareComm_of_readsRefl (D := M) (readLeft k A _ u m) (readRight k A u _ m)
    (n := cellIso k A (tensorFamilySquares n n' u) m) h₀ (readComp_map₂_refl _ _ _)
    (readComp_map₂_refl _ _ _)

/-- **The braiding of a composite half-braiding** is composed of the braidings of its factors. -/
theorem braidingCell_composite_oppEnd (h : TwoHalfBraiding (OppEnd.monoidal k A) a)
    (g : TwoHalfBraiding (OppEnd.monoidal k A) b) (l : TwoHalfBraiding (OppEnd.monoidal k A) c)
    (γ : CellOver (OppEnd.monoidal k A).toTensorAssociator
      (tensorFamily h.app (tensorFamily l.app g.app))
      (tensorFamily (tensorFamily h.app l.app) g.app) ((OppEnd.monoidal k A).assocInvApp a c b))
    (hγ : CellCompatible (idCell _) (HigherFusion.compCell
      (associatorCell (OppEnd.monoidal k A).pentagonator h.app l.app g.app) γ)
      ((OppEnd.monoidal k A).assocUnitIso a c b).hom) :
    braidingCell (tensorFamilySquares h.squares g.squares)
        (tensorMonoidality (OppEnd.monoidal k A).pentagonator h.monoidality g.monoidality) l.app =
      HigherFusion.compCell
        (associatorCell (OppEnd.monoidal k A).pentagonator h.app g.app l.app)
        (HigherFusion.compCell
          (HigherFusion.tensorCell (idCell h.app) (braidingCell g.squares g.monoidality l.app))
          (HigherFusion.compCell γ (HigherFusion.compCell
            (HigherFusion.tensorCell (braidingCell h.squares h.monoidality l.app) (idCell g.app))
            (associatorCell (OppEnd.monoidal k A).pentagonator l.app h.app g.app)))) := by
  refine eq_of_cellCompatible (Iso.refl _) (CellCompatible.id _)
    (cellCompatible_of_overCell k A fun X m => ?_)
  have eR := (cellSquare_compCell k A
    (associatorCell (OppEnd.monoidal k A).pentagonator h.app g.app l.app) _ X m).trans
    (congrArg (Pseudofunctor.compOver (A := M) (D := M) X.1.toPseudofunctor _)
      ((cellSquare_compCell k A
        (HigherFusion.tensorCell (idCell h.app) (braidingCell g.squares g.monoidality l.app)) _
        X m).trans
      (congrArg (Pseudofunctor.compOver (A := M) (D := M) X.1.toPseudofunctor _)
        ((cellSquare_compCell k A γ _ X m).trans
        (congrArg (Pseudofunctor.compOver (A := M) (D := M) X.1.toPseudofunctor _)
          (cellSquare_compCell k A
            (HigherFusion.tensorCell (braidingCell h.squares h.monoidality l.app) (idCell g.app))
            (associatorCell (OppEnd.monoidal k A).pentagonator l.app h.app g.app) X m))))))
  let S := tensorAssociator k A
  let w₁ := a.1.mapComp (b.1.map ((l.app X).hom.trans.app m)) ((g.app X).hom.trans.app (c.1.obj m))
  let w₂ := a.1.mapComp (c.1.map ((g.app X).hom.trans.app m)) ((l.app X).hom.trans.app (b.1.obj m))
  let μ := c.1.mapComp (a.1.map ((g.app X).hom.trans.app m)) ((h.app X).hom.trans.app (b.1.obj m))
  let μ' := X.1.mapComp (a.1.map ((g.app c).hom.trans.app m)) ((h.app c).hom.trans.app (b.1.obj m))
  let ν := readMiddle k A h.app g.app c X m
  let ν' := readMiddle k A h.app g.app X c m
  have h₁ := readsOver_associatorCell k A h.app g.app l.app X m
  have h₂ := (readsOver_idCell_tensorCell k A h.app (braidingCell g.squares g.monoidality l.app)
    X m).ends (P := M) (D := M)
    (whiskerRightIso (a.1.map₂Iso (readTensorFamily k A g.app l.app X m)) _)
    (whiskerRightIso (a.1.map₂Iso (readTensorFamily k A l.app g.app X m)) _)
    ((SquareComm.map a.1.toPseudofunctor (squareComm_braidingCell k A g l.app X m)).whiskerRight ν')
  have h₄ := (readsOver_tensorCell_idCell k A (braidingCell h.squares h.monoidality l.app) g.app
    X m).ends (P := M) (D := M)
    (whiskerLeftIso _ (readTensorFamily k A h.app l.app X (b.1.obj m)) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso w₂.symm _)
    (whiskerLeftIso _ (readTensorFamily k A l.app h.app X (b.1.obj m)) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso μ.symm _)
    (((squareComm_braidingCell k A h l.app X (b.1.obj m)).whiskerLeft ν.symm).comp
      (Bicategory.conjSquare_squareComm _ _ _))
  have h₅ := readsOver_associatorCell k A l.app h.app g.app X m
  have hc : X.1.toPseudofunctor.OverCell (Pseudofunctor.idOver (A := M) (D := M)
      X.1.toPseudofunctor ((tensorFamily (tensorFamily h.app l.app) g.app X).hom.trans.app m))
      (Pseudofunctor.compOver (A := M) (D := M) X.1.toPseudofunctor (cellSquare k A
        (associatorCell (OppEnd.monoidal k A).pentagonator h.app l.app g.app) X m)
        (cellSquare k A γ X m)) (cellIso k A (S.assocUnitIso a c b) (X.1.obj m)).hom
      (cellIso k A (S.assocUnitIso a c b) m).hom := by
    have := overCell_of_cellCompatible k A hγ X m
    rw [cellSquare_idCell, cellSquare_compCell] at this
    exact this
  have h₃ := readsOver_inverse (P := M) (D := M)
    (readsOver_associatorCell k A h.app l.app g.app X m) hc
  have hR := h₁.compOver (P := M) (D := M) (h₂.compOver (P := M) (D := M)
    (h₃.compOver (P := M) (D := M) (h₄.compOver (P := M) (D := M) h₅)))
  have hn : SquareComm _ _ _ _ := core_squareComm_braidIso (Q := M) _ _ _ _ _ _ _ _
    (cellSquare_braidingCell k A (tensorFamilySquares h.squares g.squares)
      (tensorMonoidality (OppEnd.monoidal k A).pentagonator h.monoidality g.monoidality) l.app X m)
  have hB := core_reads_braidIso (Q := M)
    (squareComm_natSquare_tensorFamily k A h.squares g.squares (l.app X) m)
    (splitIso_tensorMonoidality k A h.monoidality g.monoidality c X m)
    (splitIso_tensorMonoidality k A h.monoidality g.monoidality X c m)
  have hT := core_braidIso_tensor (Q := M) w₁ w₂ μ μ'
    (a.1.toPseudofunctor.map₂Iso (splitIso k A (g.monoidality c X) m) ≪≫ a.1.mapComp _ _)
    (a.1.toPseudofunctor.map₂Iso (splitIso k A (g.monoidality X c) m) ≪≫ a.1.mapComp _ _)
    (splitIso k A (h.monoidality c X) (b.1.obj m)) (splitIso k A (h.monoidality X c) (b.1.obj m))
    ν ν' (a.1.toPseudofunctor.mapSquare (natSquare k A g.squares (l.app X) m))
    (natSquare k A h.squares (l.app X) (b.1.obj m)) _ (core_mapBraidIso a.1.toPseudofunctor
      (splitIso k A (g.monoidality c X) m) (splitIso k A (g.monoidality X c) m)
      (natSquare k A g.squares (l.app X) m))
  have hL := core_reads_braidSquare (Q := M) (N := Pseudofunctor.compOver (A := M) (D := M)
    X.1.toPseudofunctor _ _) ((α_ _ _ _).symm ≪≫ whiskerRightIso w₁.symm _) hn hB hT
  have key := overCell_of_readsOver (P := M) (D := M) (F := X.1.toPseudofunctor)
    (ep := readTensorFamily k A h.app g.app c m) hL hR
    (core_reads_further (Q := M) (readComp (readAssoc k A a b c (X.1.obj m)) (readComp
      (readLeft k A a (g.app c) (X.1.obj m)) (readComp (readAssocInv k A a c b (X.1.obj m))
        (readComp (readRight k A (h.app c) b (X.1.obj m)) (readAssoc k A c a b (X.1.obj m)))))) _
      (t := 𝟙 _) rfl)
    (core_reads_further (Q := M) (readComp (readAssoc k A a b c m) (readComp
      (readLeft k A a (g.app c) m) (readComp (readAssocInv k A a c b m)
        (readComp (readRight k A (h.app c) b m) (readAssoc k A c a b m))))) _ (t := 𝟙 _) rfl)
    (overCell_dropIdentities (P := M) (D := M) _ _).inv
  exact (congrArg (fun n => Pseudofunctor.OverCell (A := M) (D := M) X.1.toPseudofunctor _ n _ _)
    eR).mpr key

end FurtherProofs.EmergentFermions

end
