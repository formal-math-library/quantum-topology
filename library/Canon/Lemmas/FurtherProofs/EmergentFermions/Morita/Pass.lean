/-
Half-braided endofunctors pass module 2-functors over the endofunctors.
-/
import Canon.Lemmas.Bicategory.PentagonSquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PassPasting

/-!
# Half-braided endofunctors pass module 2-functors

A half-braided endofunctor `X` of a module 2-category and a module 2-functor `Y` over the
endofunctors are exchanged by a module transformation. Its comparison with the actions is
associative because the half-braiding of `X` with a composite splits.

* `FurtherProofs.EmergentFermions.passComparison_assoc`: the comparison is associative.
* `FurtherProofs.EmergentFermions.passMap`: the exchange as a module transformation.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Pseudofunctor (OverCell)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {E : Type u₁} [Bicategory.{w₁, v₁} E] {F : D ⥤ᵖ E}

/-- A square after another one, with its ends replaced. -/
theorem core_pasteNat_conjSquare {a b c a' b' c' : E} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {y y₂ : b ⟶ c} {y' y₂' : b' ⟶ c'} (m : u ≫ x' ≅ x ≫ v)
    (n : v ≫ y' ≅ y ≫ w) (L : y ≅ y₂) (R : y' ≅ y₂') :
    Bicategory.conjSquare (CategoryTheory.Bicategory.pasteNat m n) (whiskerLeftIso x L)
        (whiskerLeftIso x' R) =
      CategoryTheory.Bicategory.pasteNat m (Bicategory.conjSquare n L R) := by
  ext
  simp only [Bicategory.conjSquare, CategoryTheory.Bicategory.pasteNat, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv]
  calc
    _ = 𝟙 _ ⊗≫ (((u ≫ x') ◁ R.inv) ≫ m.hom ▷ y') ⊗≫ x ◁ n.hom ⊗≫ x ◁ L.hom ▷ w ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The identities of a hexagon may be left out. -/
theorem overCell_hexagon_iff {x y w : E} {X Y W : D} {e₁ : x ⟶ F.obj X} {e₂ : y ⟶ F.obj Y}
    {e₃ : w ⟶ F.obj W} {q : x ⟶ y} {p : X ⟶ Y} {l : x ⟶ w} {l₀ : X ⟶ W} {r : w ⟶ y} {r₀ : W ⟶ Y}
    {n : q ≫ e₂ ≅ e₁ ≫ F.map p} {L : l ≫ e₃ ≅ e₁ ≫ F.map l₀} {R : r ≫ e₂ ≅ e₃ ≫ F.map r₀}
    {t : q ⟶ l ≫ r} {s : p ⟶ l₀ ≫ r₀} :
    F.OverCell (F.compOver (F.idOver e₁) (F.compOver n (F.idOver e₂)))
        (F.compOver L (F.compOver (F.idOver e₃) R))
        ((λ_ _).hom ≫ (ρ_ _).hom ≫ t ≫ l ◁ (λ_ _).inv)
        ((λ_ _).hom ≫ (ρ_ _).hom ≫ s ≫ l₀ ◁ (λ_ _).inv) ↔ F.OverCell n (F.compOver L R) t s :=
  ⟨fun h ↦ (((OverCell.rightUnitor_inv n).comp (OverCell.leftUnitor_inv _)).comp
      (h.comp ((OverCell.leftUnitor_hom R).whiskerLeft L))).of_eq (by simp)
        (congrArg F.map₂ (by simp)),
    fun h ↦ (OverCell.leftUnitor_hom _).comp ((OverCell.rightUnitor_hom n).comp
      (h.comp ((OverCell.leftUnitor_inv R).whiskerLeft L)))⟩

/-- A cell read along the sides of a hexagon. -/
theorem core_readsHexagon {x y w : E} {q : x ⟶ y} {u u₀ : x ⟶ w} {v v₀ : w ⟶ y}
    (δ : 𝟙 x ≫ q ≫ 𝟙 y ≅ u ≫ 𝟙 w ≫ v) (el : u ≅ u₀) (er : v ≅ v₀) :
    Reads δ.hom (readComp (Iso.refl _) (readComp (Iso.refl _) (Iso.refl _)))
      (readComp el (readComp (Iso.refl _) er))
      ((λ_ _).hom ≫ (ρ_ _).hom ≫ ((λ_ _ ≪≫ ρ_ _).symm ≪≫ δ ≪≫ readComp el (λ_ _ ≪≫ er)).hom ≫
        u₀ ◁ (λ_ _).inv) := by
  simp [Reads, readComp]

end Plain

open HigherFusion.LinearModuleEnd (cellIso)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

section Passing

variable (Y : ModuleTwoFunctor (evalModule k A) (evalModule k A))

/-- The exchange square of a composite of three transformations. -/
theorem exchangeSquare_comp₃ {P Q R S : LinearModuleEnd k A} (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ S)
    (m : M) : exchangeSquare Y (a ≫ b ≫ c) m = Y.toPseudofunctor.compOver (exchangeSquare Y a m)
      (Y.toPseudofunctor.compOver (exchangeSquare Y b m) (exchangeSquare Y c m)) :=
  (exchangeSquare_comp Y a (b ≫ c) m).trans (congrArg _ (exchangeSquare_comp Y b c m))

variable {P : LinearModuleEnd k A}

/-- Passing an endofunctor, beside one that acts afterwards, reads as the image of its exchanged
square. -/
theorem readsOver_exchangedLeft (G : LinearModuleEnd k A) {H : LinearModuleEnd k A}
    (t : (LinearModuleEnd.monoidal k A).tensorObj P H ⟶
      (LinearModuleEnd.monoidal k A).tensorObj H P) (m : M) :
    ReadsOver Y.toPseudofunctor
      (exchangeSquare Y ((LinearModuleEnd.monoidal k A).tensorHom t (𝟙 G)) m)
      (OppEnd.readLeft k A G t (Y.obj m)) (OppEnd.readLeft k A G t m)
      (exchangeSplitRight Y G H P m) (exchangeSplitRight Y G P H m)
      (exchangeImage Y G (exchangedSquare Y t m)) :=
  ((readsOver_exchangeSquare_left Y G t m).trans (F := Y.toPseudofunctor)
    ((readsOver_iff_squareComm (F := Y.toPseudofunctor)
      (L := whiskerRightIso (G.1.map₂Iso (exchangeSplit Y H P m)) _)
      (R := whiskerRightIso (G.1.map₂Iso (exchangeSplit Y P H m)) _)).2
      ((SquareComm.map G.1.toPseudofunctor (conjSquare_squareComm (exchangeSquare Y t m)
        (exchangeSplit Y H P m) (exchangeSplit Y P H m))).whiskerRight (exchangeNat Y G _)))).congr
          (F := Y.toPseudofunctor) (Category.comp_id _) (Category.comp_id _) rfl rfl

/-- The exchanged square of passing an endofunctor at an object on which another one has acted. -/
def exchangedRight {G : LinearModuleEnd k A} (t : (LinearModuleEnd.monoidal k A).tensorObj P G ⟶
      (LinearModuleEnd.monoidal k A).tensorObj G P) (H : LinearModuleEnd k A) (m : M) :
    t.hom.trans.app (H.1.obj (Y.obj m)) ≫ P.1.map (G.1.map (Y.χApp H m) ≫ Y.χApp G (H.1.obj m)) ≫
        Y.χApp P (G.1.obj (H.1.obj m)) ≅
      (G.1.map (P.1.map (Y.χApp H m) ≫ Y.χApp P (H.1.obj m)) ≫ Y.χApp G (P.1.obj (H.1.obj m))) ≫
        Y.map (t.hom.trans.app (H.1.obj m)) :=
  Bicategory.conjSquare (CategoryTheory.Bicategory.pasteNat
      (t.hom.trans.naturality (Y.χApp H m)).symm (exchangedSquare Y t (H.1.obj m)))
    ((α_ _ _ _).symm ≪≫
      whiskerRightIso (G.1.mapComp (P.1.map (Y.χApp H m)) (Y.χApp P (H.1.obj m))).symm _)
    ((α_ _ _ _).symm ≪≫
      whiskerRightIso (P.1.mapComp (G.1.map (Y.χApp H m)) (Y.χApp G (H.1.obj m))).symm _)

/-- Passing an endofunctor, beside one that acts before, reads as its exchanged square. -/
theorem readsOver_exchangedRight {G : LinearModuleEnd k A}
    (t : (LinearModuleEnd.monoidal k A).tensorObj P G ⟶
      (LinearModuleEnd.monoidal k A).tensorObj G P) (H : LinearModuleEnd k A) (m : M) :
    ReadsOver Y.toPseudofunctor
      (exchangeSquare Y ((LinearModuleEnd.monoidal k A).tensorHom (𝟙 H) t) m)
      (OppEnd.readRight k A t H (Y.obj m)) (OppEnd.readRight k A t H m)
      (exchangeSplitLeft Y G P H m) (exchangeSplitLeft Y P G H m) (exchangedRight Y t H m) := by
  let L := (α_ _ _ _).symm ≪≫ whiskerRightIso (G.1.mapComp (P.1.map (Y.χApp H m))
    (Y.χApp P (H.1.obj m))).symm (Y.χApp G (P.1.obj (H.1.obj m)))
  let R := (α_ _ _ _).symm ≪≫ whiskerRightIso (P.1.mapComp (G.1.map (Y.χApp H m))
    (Y.χApp G (H.1.obj m))).symm (Y.χApp P (G.1.obj (H.1.obj m)))
  have e := (congrArg (fun q ↦ Bicategory.conjSquare (B := M) q L R)
    (core_pasteNat_conjSquare (E := M) (t.hom.trans.naturality (Y.χApp H m)).symm
      (exchangeSquare Y t (H.1.obj m)) (exchangeSplit Y G P (H.1.obj m))
        (exchangeSplit Y P G (H.1.obj m)))).symm.trans
    (CategoryTheory.Bicategory.conjSquare_trans (D := M) (exchangeAt Y t (Y.χApp H m))
      (whiskerLeftIso _ (exchangeSplit Y G P (H.1.obj m)))
      (whiskerLeftIso _ (exchangeSplit Y P G (H.1.obj m))) L R)
  have h := (readsOver_exchangeSquare_right Y t H m).trans
    (F := Y.toPseudofunctor) ((readsOver_iff_squareComm (F := Y.toPseudofunctor)).2
      (conjSquare_squareComm (exchangeAt Y t (Y.χApp H m))
        (whiskerLeftIso _ (exchangeSplit Y G P (H.1.obj m)) ≪≫ L)
        (whiskerLeftIso _ (exchangeSplit Y P G (H.1.obj m)) ≪≫ R)))
  rw [← e] at h
  exact h.congr (F := Y.toPseudofunctor) (Category.comp_id _) (Category.comp_id _) rfl rfl

variable {G H : LinearModuleEnd k A}
  (t : (LinearModuleEnd.monoidal k A).tensorObj P ((OppEnd.monoidal k A).tensorObj G H) ⟶
    (LinearModuleEnd.monoidal k A).tensorObj ((OppEnd.monoidal k A).tensorObj G H) P)
  (tG : (LinearModuleEnd.monoidal k A).tensorObj P G ⟶ (LinearModuleEnd.monoidal k A).tensorObj G P)
  (tH : (LinearModuleEnd.monoidal k A).tensorObj P H ⟶ (LinearModuleEnd.monoidal k A).tensorObj H P)

/-- Passing a composite, as a composite with associativity. -/
abbrev passWhole : (LinearModuleEnd.monoidal k A).tensorObj
      ((LinearModuleEnd.monoidal k A).tensorObj P H) G ⟶ (LinearModuleEnd.monoidal k A).tensorObj H
        ((LinearModuleEnd.monoidal k A).tensorObj G P) :=
  (LinearModuleEnd.monoidal k A).assocApp P H G ≫ t ≫ (LinearModuleEnd.monoidal k A).assocApp H G P

/-- Passing the factors of a composite, one after the other. -/
abbrev passFactors : (LinearModuleEnd.monoidal k A).tensorObj
      ((LinearModuleEnd.monoidal k A).tensorObj P H) G ⟶ (LinearModuleEnd.monoidal k A).tensorObj H
        ((LinearModuleEnd.monoidal k A).tensorObj G P) :=
  (LinearModuleEnd.monoidal k A).tensorHom tH (𝟙 G) ≫
    (LinearModuleEnd.monoidal k A).assocApp H P G ≫
      (LinearModuleEnd.monoidal k A).tensorHom (𝟙 H) tG

/-- A cell between the two ways to pass a composite, without identities and tensor products. -/
abbrev splitPass {m : M} (δ : (passWhole t).hom.trans.app m ≅ (passFactors tG tH).hom.trans.app m) :
    t.hom.trans.app m ≅ G.1.map (tH.hom.trans.app m) ≫ tG.hom.trans.app (H.1.obj m) :=
  (λ_ _ ≪≫ ρ_ _).symm ≪≫ δ ≪≫
    readComp (OppEnd.readLeft k A G tH m) (λ_ _ ≪≫ OppEnd.readRight k A tG H m)

/-- Cells between the two ways to pass a composite lie over one another if and only if the exchanged
square of the composite lies over the pasting of those of the factors. -/
theorem overCell_splitPass_iff {m : M}
    (δ : (passWhole t).hom.trans.app (Y.obj m) ≅ (passFactors tG tH).hom.trans.app (Y.obj m))
    (δ' : (passWhole t).hom.trans.app m ≅ (passFactors tG tH).hom.trans.app m) :
    Y.toPseudofunctor.OverCell (exchangeSquare Y (passWhole t) m)
        (exchangeSquare Y (passFactors tG tH) m) δ.hom δ'.hom ↔
      Y.toPseudofunctor.OverCell
        (Bicategory.conjSquare (exchangedSquare Y t m)
          (whiskerLeftIso (G.1.map (H.1.map (Y.χApp P m)))
              (exchangeSplit Y G H (P.1.obj m)) ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso (G.1.mapComp _ _).symm _)
          (whiskerRightIso (P.1.map₂Iso (exchangeSplit Y G H m)) _))
        (Y.toPseudofunctor.compOver (exchangeImage Y G (exchangedSquare Y tH m))
          (exchangedRight Y tG H m))
        (splitPass t tG tH δ).hom (splitPass t tG tH δ').hom := by
  let E := LinearModuleEnd.monoidal k A
  let T := OppEnd.monoidal k A
  have h₁ := (readsOver_exchangeSquare_assocInv Y G H P m).compOver (F := Y.toPseudofunctor)
    (((readsOver_iff_squareComm (F := Y.toPseudofunctor)).2 (conjSquare_squareComm
      (exchangeSquare Y t m) (exchangeSplitLeft Y G H P m)
      (exchangeSplitRight Y P G H m))).compOver (F := Y.toPseudofunctor)
        (readsOver_exchangeSquare_assocInv Y P G H m))
  have h₂ := (readsOver_exchangedLeft Y G tH m).compOver (F := Y.toPseudofunctor)
    ((readsOver_exchangeSquare_assocInv Y G P H m).compOver (F := Y.toPseudofunctor)
      (readsOver_exchangedRight Y tG H m))
  have e₁ : exchangeSquare Y (passWhole t) m = _ := exchangeSquare_comp₃ Y (E.assocApp P H G) t _ m
  have e₂ : exchangeSquare Y (passFactors tG tH) m = _ :=
    exchangeSquare_comp₃ Y (E.tensorHom tH (𝟙 G)) _ (E.tensorHom (𝟙 H) tG) m
  have e := CategoryTheory.Bicategory.conjSquare_trans (D := M) (exchangeSquare Y t m)
    (exchangeSplit Y (T.tensorObj G H) P m) (exchangeSplit Y P (T.tensorObj G H) m)
    (whiskerLeftIso (G.1.map (H.1.map (Y.χApp P m))) (exchangeSplit Y G H (P.1.obj m)) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (G.1.mapComp _ _).symm _)
    (whiskerRightIso (P.1.map₂Iso (exchangeSplit Y G H m)) _)
  rw [e₁, e₂]
  exact e.symm ▸ (h₁.overCell_iff (F := Y.toPseudofunctor) h₂ (core_readsHexagon (E := M) δ _ _)
    (core_readsHexagon (E := M) δ' _ _)).trans (overCell_hexagon_iff (F := Y.toPseudofunctor))

end Passing

variable (X : HalfBraided (LinearModuleEnd.monoidal k A))

section Functor

variable (Y : ModuleTwoFunctor (evalModule k A) (evalModule k A))

/-- **The comparison of the exchange with the actions is associative.** -/
theorem passComparison_assoc : ComparisonAssoc (F := Y.comp (sharpFunctor X))
    (G := (sharpFunctor X).comp Y) (t := exchange Y X.obj) (passComparison X Y) := by
  refine (comparisonAssoc_iff (P := Y.comp (sharpFunctor X)) (Q := (sharpFunctor X).comp Y)
    (t := exchange Y X.obj) (passComparison X Y)).2 fun G H m ↦ ?_
  have h₁ := exchangeSplit_composite (sharpFunctor X) Y G H m
  have h₂ := exchangeSplit_composite Y (sharpFunctor X) G H m
  rw [exchangeNat_sharpFunctor, exchangeSplit_sharpFunctor] at h₂
  rw [exchangeSplit_sharpFunctor] at h₁
  rw [h₁, h₂, comparisonSquare_passComparison, comparisonSquare_passComparison,
    comparisonSquare_passComparison]
  exact core_passAssociative (D := M) (E := M) (Y := Y.toPseudofunctor) (G := G.1.toPseudofunctor)
    (F := X.obj.1.toPseudofunctor) _ _ _ _ _ _ _ _ _ ((overCell_splitPass_iff Y _ _ _
      (cellIso k A (X.braiding.monoidality H G) _) (cellIso k A (X.braiding.monoidality H G) _)).1
        (exchangeSquare_map₂ Y (X.braiding.monoidality H G).hom m))

end Functor

/-- **A half-braided endofunctor passes a module 2-functor over the endofunctors.** -/
def passMap (Y : LinearModuleEnd k (evalModule k A)) :
    (OppEnd.monoidal k (evalModule k A)).tensorObj (sharpObj X) Y ⟶
      (OppEnd.monoidal k (evalModule k A)).tensorObj Y (sharpObj X) :=
  InducedBicategory.mkHom (transformationOfComparison (F := Y.1.comp (sharpFunctor X))
    (G := (sharpFunctor X).comp Y.1) (exchange Y.1 X.obj) (passComparison X Y.1)
    (passComparison_natural X Y.1) (passComparison_assoc X Y.1))

end FurtherProofs.EmergentFermions

end
