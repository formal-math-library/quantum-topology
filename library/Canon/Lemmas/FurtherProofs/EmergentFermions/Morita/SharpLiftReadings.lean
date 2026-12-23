/-
Cells over the comparisons of three half-braided endofunctors, read.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SharpLift
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ThroughPassComposite
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TripleExchange

/-!
# The cells over the comparison of tensor products, read

At a module 2-functor `T` over the endofunctors, the square of the comparison of tensor products
reads as the half-braiding exchanged with `T`. For three half-braided endofunctors the squares with
one of them before, after or inside the comparison read as passing one or two of them.

* `FurtherProofs.EmergentFermions.readsOver_sharpLift`: the square of the comparison.
* `FurtherProofs.EmergentFermions.readsOver_sharpLift_tensor`,
  `FurtherProofs.EmergentFermions.readsOver_sharpLift_assoc`: a tensor product as a factor.
* `FurtherProofs.EmergentFermions.readsOver_idCell_sharpLift`,
  `FurtherProofs.EmergentFermions.readsOver_sharpLift_idCell`: a third endofunctor beside it.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Pseudofunctor (OverCell)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- An identity on the left drops out of a reading. -/
theorem core_readLeftUnitor {a b : D} (f : a ⟶ b) :
    (readComp (Iso.refl (𝟙 a)) (Iso.refl f) ≪≫ λ_ f).hom = (λ_ f).hom := by
  simp [readComp]

/-- An identity on the right drops out of a reading. -/
theorem core_readRightUnitor {a b : D} {f g : a ⟶ b} (e : f ≅ g) :
    (readComp (e ≪≫ Iso.refl g) (Iso.refl (𝟙 b)) ≪≫ ρ_ g).hom = (ρ_ f ≪≫ e).hom := by
  simp [readComp]

/-- Identities before the readings of two ends. -/
theorem core_readsAfterRefl {o p q r s t : D} {f₁ f₁' : o ⟶ p} {f₂ : p ⟶ q} {f₃ f₃' : q ⟶ r}
    {g₁ : o ⟶ s} {g₂ g₂' : s ⟶ t} {g₃ g₃' : t ⟶ r} {η : f₁ ≫ f₂ ≫ f₃ ⟶ (g₁ ≫ g₂) ≫ g₃}
    {η' : f₁' ≫ f₂ ≫ f₃' ⟶ (g₁ ≫ g₂') ≫ g₃'} {e₁ : f₁ ≅ f₁'} {e₃ : f₃ ≅ f₃'} {d₂ : g₂ ≅ g₂'}
    {d₃ : g₃ ≅ g₃'} (h : Reads η (readComp e₁ (readComp (Iso.refl f₂) e₃))
      (readComp (readComp (Iso.refl g₁) d₂) d₃) η') :
    Reads η (readComp e₁ (whiskerLeftIso f₂ e₃)) (readComp (whiskerLeftIso g₁ d₂) d₃) η' := by
  have hr {a b c : D} (f : a ⟶ b) {g g' : b ⟶ c} (e : g ≅ g') :
      readComp (Iso.refl f) e = whiskerLeftIso f e := Iso.ext (by simp [readComp])
  rwa [hr, hr] at h

/-- A square between two squares, read from its other side. -/
theorem core_readsSquareComm {a b a' b' : D} {u : a ⟶ a'} {v : b ⟶ b'} {x y : a ⟶ b}
    {x' y' : a' ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {m : u ≫ y' ≅ y ≫ v} {s : x ≅ y} {s' : x' ≅ y'}
    (h : SquareComm n m s.hom s'.hom) :
    Reads n.symm.hom (readComp s (Iso.refl v)) (readComp (Iso.refl u) s') m.symm.hom := by
  unfold SquareComm at h
  simp only [Reads, readComp, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.refl_hom, id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
  rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (L : CentreLaws (LinearModuleEnd.monoidal k A))
  (X Y Z : HalfBraided (LinearModuleEnd.monoidal k A))
  (T : LinearModuleEnd k (evalModule k A)) (m : M)

/-- **The square of the comparison reads as the exchanged half-braiding.** -/
theorem readsOver_sharpLift :
    ReadsOver T.1.toPseudofunctor (OppEnd.cellSquare k (evalModule k A) (sharpLift L X Y) T m)
      (λ_ (sharpApp Y X.obj (T.1.obj m))) (λ_ (sharpApp Y X.obj m))
      (OppEnd.readTensorFamily k (evalModule k A) (sharpBraiding X).app (sharpBraiding Y).app T m)
      (exchangeSplit T.1 Y.obj X.obj m) (passedSquare Y T.1 X.obj m) := by
  have h₂ : ReadsOver T.1.toPseudofunctor (OppEnd.cellSquare k (evalModule k A)
      (sharpCell (L.braidApp Y X)) T m) (Iso.refl _) (Iso.refl _)
      (exchangeSplit T.1 X.obj Y.obj m) (exchangeSplit T.1 Y.obj X.obj m)
      (passedSquare Y T.1 X.obj m) := by
    rw [cellSquare_sharpCell]
    exact (readsOver_iff_squareComm (F := T.1.toPseudofunctor)).2 (conjSquare_squareComm _ _ _)
  have h := readsOver_compCell _ _ T m (readsOver_mergeLift L X Y T m) h₂
  exact (h.trans (F := T.1.toPseudofunctor) ((readsOver_refl_iff (F := T.1.toPseudofunctor)).2
    (OverCell.leftUnitor_hom (F := T.1.toPseudofunctor) (passedSquare Y T.1 X.obj m)))).congr
      (F := T.1.toPseudofunctor) (core_readLeftUnitor (D := M) _) (core_readLeftUnitor (D := M) _)
        (Category.comp_id _) (Category.comp_id _)

/-- The comparison of `X` with the tensor product of `Y` and `Z`. -/
theorem readsOver_sharpLift_tensor :
    ReadsOver T.1.toPseudofunctor
      (OppEnd.cellSquare k (evalModule k A) (sharpLift L X (L.tensor.obj (Y, Z))) T m)
      (λ_ _ ≪≫ readTensorBraiding Y Z X.obj (T.1.obj m)) (λ_ _ ≪≫ readTensorBraiding Y Z X.obj m)
      (OppEnd.readTensorFamily k (evalModule k A) (sharpBraiding X).app
          (sharpBraiding (L.tensor.obj (Y, Z))).app T m ≪≫
        whiskerRightIso (X.obj.1.map₂Iso (exchangeSplit T.1 Z.obj Y.obj m)) _)
      (exchangeSplitLeft T.1 Z.obj Y.obj X.obj m)
      (T.1.toPseudofunctor.compOver (exchangedRight T.1 (Z.braiding.app X.obj) Y.obj m)
        (exchangeImage T.1 Z.obj (passedSquare Y T.1 X.obj m))) :=
  (readsOver_sharpLift L X (L.tensor.obj (Y, Z)) T m).trans (F := T.1.toPseudofunctor)
    (readsOver_passedSquare_tensor L Z Y T.1 X.obj m)

/-- The comparison of `Y` and `Z`, after `X`. -/
theorem readsOver_idCell_sharpLift :
    ReadsOver T.1.toPseudofunctor
      (OppEnd.cellSquare k (evalModule k A)
        (HigherFusion.tensorCell (idCell (sharpBraiding X).app) (sharpLift L Y Z)) T m)
      (OppEnd.readLeft k (evalModule k A) (sharpObj X) ((sharpTensor L).app (Y, Z)) (T.1.obj m) ≪≫
        X.obj.1.map₂Iso (λ_ _))
      (OppEnd.readLeft k (evalModule k A) (sharpObj X) ((sharpTensor L).app (Y, Z)) m ≪≫
        X.obj.1.map₂Iso (λ_ _))
      (OppEnd.readFamilyRight k (evalModule k A) (sharpBraiding X).app (sharpBraiding Y).app
        (sharpBraiding Z).app T m)
      (OppEnd.readTensorFamily k (evalModule k A) (sharpBraiding X).app
          (sharpBraiding (L.tensor.obj (Y, Z))).app T m ≪≫
        whiskerRightIso (X.obj.1.map₂Iso (exchangeSplit T.1 Z.obj Y.obj m)) _)
      (exchangeImage T.1 X.obj (passedSquare Z T.1 Y.obj m)) := by
  have h :=
    readsOver_idCell_tensorCell k (evalModule k A) (sharpBraiding X).app (sharpLift L Y Z) T m
  exact h.trans (F := T.1.toPseudofunctor)
    (readsOver_exchangeImage T.1 X.obj (readsOver_sharpLift L Y Z T m))

/-- The exchange with the composite of `G` and `H`, split after the exchange with `K`. -/
abbrev splitBefore (G H K : LinearModuleEnd k A) :
    G.1.map (H.1.map (T.1.χApp K m)) ≫
        T.1.χApp ((OppEnd.monoidal k A).tensorObj G H) (K.1.obj m) ≅
      G.1.map (H.1.map (T.1.χApp K m) ≫ T.1.χApp H (K.1.obj m)) ≫
        T.1.χApp G (H.1.obj (K.1.obj m)) :=
  whiskerLeftIso _ (exchangeSplit T.1 G H (K.1.obj m)) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (G.1.mapComp _ _).symm _

/-- The comparison of `X` and `Y`, before `Z`. -/
theorem readsOver_sharpLift_idCell :
    ReadsOver T.1.toPseudofunctor
      (OppEnd.cellSquare k (evalModule k A)
        (HigherFusion.tensorCell (sharpLift L X Y) (idCell (sharpBraiding Z).app)) T m)
      (OppEnd.readRight k (evalModule k A) ((sharpTensor L).app (X, Y)) (sharpObj Z) (T.1.obj m) ≪≫
        λ_ _)
      (OppEnd.readRight k (evalModule k A) ((sharpTensor L).app (X, Y)) (sharpObj Z) m ≪≫ λ_ _)
      (OppEnd.readFamilyLeft k (evalModule k A) (sharpBraiding X).app (sharpBraiding Y).app
        (sharpBraiding Z).app T m)
      (OppEnd.readTensorFamily k (evalModule k A) (sharpBraiding (L.tensor.obj (X, Y))).app
          (sharpBraiding Z).app T m ≪≫ splitBefore T m Y.obj X.obj Z.obj)
      (exchangedRight T.1 (Y.braiding.app X.obj) Z.obj m) := by
  have h :=
    readsOver_tensorCell_idCell k (evalModule k A) (sharpLift L X Y) (sharpBraiding Z).app T m
  have h₁ := core_readsAfterRefl (D := M) (Reads.pasteNat (core_readsSquareComm (D := M)
    (SquareComm.leftUnitor_hom (C := M)
      ((Y.braiding.app X.obj).hom.trans.naturality (T.1.χApp Z.obj m))) (s := λ_ _) (s' := λ_ _))
    (readsOver_sharpLift L X Y T (Z.obj.1.obj m)))
  exact ((h.trans (F := T.1.toPseudofunctor) h₁).trans (F := T.1.toPseudofunctor)
    ((readsOver_iff_squareComm (F := T.1.toPseudofunctor)).2 (conjSquare_squareComm _ _ _))).congr
      (F := T.1.toPseudofunctor) (Category.comp_id _) (Category.comp_id _) (Category.assoc _ _ _)
      (Category.assoc _ _ _)

/-- The comparison of the tensor product of `X` and `Y` with `Z`. -/
theorem readsOver_sharpLift_assoc :
    ReadsOver T.1.toPseudofunctor
      (OppEnd.cellSquare k (evalModule k A) (HigherFusion.compCell
        (sharpLift L (L.tensor.obj (X, Y)) Z) (sharpCell (L.assocHom.app ((X, Y), Z)))) T m)
      (ρ_ _ ≪≫ λ_ _) (ρ_ _ ≪≫ λ_ _)
      (OppEnd.readTensorFamily k (evalModule k A) (sharpBraiding (L.tensor.obj (X, Y))).app
          (sharpBraiding Z).app T m ≪≫ splitBefore T m Y.obj X.obj Z.obj)
      (exchangeSplitLeft T.1 Z.obj Y.obj X.obj m) (exchangedBoth Z T.1 m Y.obj X.obj) := by
  have h₁ := (readsOver_sharpLift L (L.tensor.obj (X, Y)) Z T m).trans (F := T.1.toPseudofunctor)
    ((readsOver_iff_squareComm (F := T.1.toPseudofunctor)).2 (conjSquare_squareComm
      (passedSquare Z T.1 (L.tensor.obj (X, Y)).obj m) (splitBefore T m Y.obj X.obj Z.obj)
      (whiskerRightIso (Z.obj.1.map₂Iso (exchangeSplit T.1 Y.obj X.obj m)) _)))
  have h₂ : ReadsOver T.1.toPseudofunctor (OppEnd.cellSquare k (evalModule k A)
      (sharpCell (L.assocHom.app ((X, Y), Z))) T m) (Iso.refl _) (Iso.refl _)
      (exchangeSplitRight T.1 Z.obj Y.obj X.obj m) (exchangeSplitLeft T.1 Z.obj Y.obj X.obj m)
      (T.1.toPseudofunctor.idOver _) := by
    rw [cellSquare_sharpCell]
    exact readsOver_exchangeSquare_assocInv T.1 Z.obj Y.obj X.obj m
  exact ((readsOver_compCell _ _ T m h₁ h₂).trans (F := T.1.toPseudofunctor)
    ((readsOver_refl_iff (F := T.1.toPseudofunctor)).2
      (conjSquare_passedSquare Z T.1 m Y.obj X.obj ▸
        OverCell.rightUnitor_hom (F := T.1.toPseudofunctor) _))).congr (F := T.1.toPseudofunctor)
        (core_readRightUnitor (D := M) _) (core_readRightUnitor (D := M) _) (Category.comp_id _)
        (Category.comp_id _)

end FurtherProofs.EmergentFermions

end
