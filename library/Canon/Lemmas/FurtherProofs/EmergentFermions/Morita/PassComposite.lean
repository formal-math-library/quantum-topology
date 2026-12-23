/-
Passing a half-braided endofunctor through a composite.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.AssociatorSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PassTransformation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SplitSquare

/-!
# Passing a half-braided endofunctor through a composite

A half-braided endofunctor passes a composite of two module 2-functors over the endofunctors as it
passes the two one after the other, up to unitors. This is an invertible module modification.

* `FurtherProofs.EmergentFermions.passCompositeIso`: the modification.
* `FurtherProofs.EmergentFermions.passSplit`: the same between tensor products.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory (pasteNat)
open HigherFusion.ModuleTwoFunctor (postTransformation preTransformation assocTransformationInv
  assocχIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- Inverted squares with split ends, made from equal squares, are equal. -/
theorem core_invertSquare_congr {o o' p p' q q' : Q} {t : o ⟶ o'} {t' : p ⟶ p'} {x : o ⟶ q}
    {h : q ⟶ p} {y : o' ⟶ q'} {k : q' ⟶ p'} {f : o' ⟶ p'} {g : o ⟶ p} {S S' : t ≫ f ≅ g ≫ t'}
    (hS : S = S') {j j' : g ≅ x ≫ h} (hj : j = j') {i i' : f ≅ y ≫ k} (hi : i = i') :
    invertSquare (Bicategory.conjSquare S j i) = invertSquare (Bicategory.conjSquare S' j' i') := by
  subst hS hj hi
  rfl

/-- Two pasted squares padded with identity squares, up to equal squares. -/
theorem core_unitorsNat {o o' p p' r r' : Q} {af : o ⟶ o'} {af' : p ⟶ p'} {af'' : r ⟶ r'}
    {χ₁ : o ⟶ p} {χ₁' : o' ⟶ p'} {χ₂ : p ⟶ r} {χ₂' : p' ⟶ r'} (P₁ : af ≫ χ₁' ≅ χ₁ ≫ af')
    (P₂ : af' ≫ χ₂' ≅ χ₂ ≫ af'') (P : af ≫ χ₁' ≫ χ₂' ≅ (χ₁ ≫ χ₂) ≫ af'')
    {N : af ≫ 𝟙 o' ≫ (χ₁' ≫ χ₂') ≫ 𝟙 r' ≅ (𝟙 o ≫ (χ₁ ≫ χ₂) ≫ 𝟙 r) ≫ af''}
    {N' : af ≫ χ₁' ≫ 𝟙 p' ≫ χ₂' ≅ (χ₁ ≫ 𝟙 p ≫ χ₂) ≫ af''}
    (hN : N = pasteNat (idNat af) (pasteNat P (idNat af'')))
    (hN' : N' = pasteNat P₁ (pasteNat (idNat af') P₂)) (hP : P = pasteNat P₁ P₂) :
    af ◁ (passTensorCellIso χ₁' χ₂').hom ≫ N'.hom =
      N.hom ≫ (passTensorCellIso χ₁ χ₂).hom ▷ af'' := by
  rw [hN, hN']
  exact core_cellMonoidal P₁ P₂ P (congrArg Iso.hom hP)

/-- The image of the unitors between two composites. -/
theorem core_mapUnitors {P : Type u₁} [Bicategory.{w₁, v₁} P] (F : P ⥤ᵖ Q) {o p r : P} (f : o ⟶ p)
    (g : p ⟶ r) :
    F.map₂ (λ_ ((f ≫ g) ≫ 𝟙 r) ≪≫ ρ_ (f ≫ g)).hom ≫ (F.map₂Iso (whiskerLeftIso f (λ_ g))).inv =
      F.map₂ (passTensorCellIso f g).hom := by
  simp

variable {a b c : Q} {f f' : a ⟶ b} {g g' : b ⟶ c}

/-- The component of `passSplit` as a composite. -/
theorem core_passSplitApp (l : f' ≅ f) (e : g' ≅ g) {r : g ⟶ g'} (hr : r = e.inv) :
    ((λ_ _ ≪≫ ρ_ (f ≫ g)) ≪≫ (readComp l (λ_ _ ≪≫ e)).symm).hom =
      (passTensorCellIso f g).hom ≫ f ◁ 𝟙 b ◁ r ≫ l.inv ▷ (𝟙 b ≫ g') := by
  subst hr
  simp [readComp]

/-- Whiskering an identity changes nothing. -/
theorem core_compWhiskerId {h : a ⟶ c} (η : h ⟶ f ≫ g) : η ≫ f ◁ 𝟙 g = η := by
  simp

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (X : HalfBraided (LinearModuleEnd.monoidal k A)) (Y Y' : LinearModuleEnd k (evalModule k A))

/-- Passing a composite at once. -/
abbrev passOnce : Y'.1.comp (Y.1.comp (sharpFunctor X)) ⟶
    ((sharpFunctor X).comp Y'.1).comp Y.1 :=
  assocTransformationInv Y'.1 Y.1 (sharpFunctor X) ≫
    (passMap X ((OppEnd.monoidal k (evalModule k A)).tensorObj Y Y')).hom ≫
      assocTransformationInv (sharpFunctor X) Y'.1 Y.1

/-- Passing the factors of a composite one after the other. -/
abbrev passTwice : Y'.1.comp (Y.1.comp (sharpFunctor X)) ⟶
    ((sharpFunctor X).comp Y'.1).comp Y.1 :=
  preTransformation Y'.1 (passMap X Y).hom ≫
    assocTransformationInv Y'.1 (sharpFunctor X) Y.1 ≫ postTransformation (passMap X Y').hom Y.1

/-- The square by which a composite is passed, from those of the factors. -/
theorem passSquare_composite (H : LinearModuleEnd k A) (m : M) :
    whiskerLeftIso _ (assocχIso (sharpFunctor X) Y'.1 Y.1 H m) ≪≫
        actionSquare (passMap X ((OppEnd.monoidal k (evalModule k A)).tensorObj Y Y')).hom H m ≪≫
          whiskerRightIso (assocχIso Y'.1 Y.1 (sharpFunctor X) H m) _ =
      whiskerRightIso (H.1.mapComp (Y.1.χApp X.obj (Y'.1.obj m)) (Y.1.map (Y'.1.χApp X.obj m))) _ ≪≫
        sqVPaste (actionSquare (preTransformation Y'.1 (passMap X Y).hom) H m)
          (actionSquare (postTransformation (passMap X Y').hom Y.1) H m ≪≫
            whiskerRightIso (assocχIso Y'.1 (sharpFunctor X) Y.1 H m) _) := by
  have e := (actionSquare_passMap X ((OppEnd.monoidal k (evalModule k A)).tensorObj Y Y') H m).trans
    (core_invertSquare_congr (Q := M) (exchangeSquare_composite Y'.1 Y.1 (X.braiding.app H) m)
      (exchangeSplit_composite Y'.1 Y.1 H X.obj m) (exchangeSplit_composite Y'.1 Y.1 X.obj H m))
  rw [e, actionSquare_pre, actionSquare_post, actionSquare_passMap, actionSquare_passMap]
  exact invertSquare_splitComposite (D := M) (E := M) Y.1.toPseudofunctor
    (exchangeNat Y.1 X.obj (Y'.1.χApp H m)) (exchangeSplit Y.1 X.obj H (Y'.1.obj m))
    (exchangeSplit Y'.1 X.obj H m) (exchangeSquare Y.1 (X.braiding.app H) (Y'.1.obj m))
    (exchangeSquare Y'.1 (X.braiding.app H) m) (exchangeSplit Y.1 H X.obj (Y'.1.obj m))
    (exchangeSplit Y'.1 H X.obj m) (exchangeNat Y.1 H (Y'.1.χApp X.obj m)) (X.obj.1.mapComp _ _)
    (H.1.mapComp _ _)

/-- The unitors between the two passings, as a modification. -/
def passCompositeModification : (passOnce X Y Y').trans ≅ (passTwice X Y Y').trans :=
  Pseudofunctor.StrongTrans.isoMk
    (fun m ↦ passTensorCellIso (Y.1.χApp X.obj (Y'.1.obj m)) (Y.1.map (Y'.1.χApp X.obj m)))
    fun {m m'} x ↦ by
      have hn : ∀ {F₀ F₁ F₂ : ModuleTwoFunctor (evalModule k A) (evalModule k A)}
          (θ : F₀ ⟶ F₁) (φ : F₁ ⟶ F₂), (θ ≫ φ).trans.naturality x =
            CategoryTheory.Bicategory.pasteNat (θ.trans.naturality x) (φ.trans.naturality x) :=
        fun θ φ ↦ naturality_comp_eq_pasteNat θ.trans φ.trans x
      exact core_unitorsNat (Q := M) (exchangeNat Y.1 X.obj (Y'.1.map x))
        (Y.1.toPseudofunctor.mapSquare (exchangeNat Y'.1 X.obj x))
        (exchangeNat (Y'.1.comp Y.1) X.obj x)
        ((hn _ _).trans (congrArg (CategoryTheory.Bicategory.pasteNat (M := M) _) (hn _ _)))
        ((hn _ _).trans (congrArg (CategoryTheory.Bicategory.pasteNat (M := M) _) (hn _ _)))
        (exchangeNat_composite Y'.1 Y.1 X.obj x)

/-- **Passing a composite is passing its factors one after the other.** -/
def passCompositeIso : passOnce X Y Y' ≅ passTwice X Y Y' :=
  ModuleTwoFunctor.isoMk (passCompositeModification X Y Y')
    ((isModuleModification_iff _).2 fun H m ↦ by
      have h₁ := actionSquare_betweenAssoc Y'.1 Y.1 (sharpFunctor X) (sharpFunctor X) Y'.1 Y.1
        (passMap X ((OppEnd.monoidal k (evalModule k A)).tensorObj Y Y')).hom H m
      have h₂ := actionSquare_aroundAssoc Y'.1 (sharpFunctor X) Y.1
        (preTransformation Y'.1 (passMap X Y).hom) (postTransformation (passMap X Y').hom Y.1) H m
      exact ((core_legsCongr (Q := M) h₁ (passSquare_composite X Y Y' H m) rfl rfl).comp
        (LegsComm.inv (B := M) (H.1.map₂Iso _) _ h₂)).of_eq
          (core_mapUnitors (P := M) (Q := M) H.1.toPseudofunctor _ _) (Category.assoc _ _ _))

/-- Passing a composite of two module 2-functors, at an object. -/
def passSplitApp (m : M) :
    ((OppEnd.monoidal k (evalModule k A)).assocApp (sharpObj X) Y Y' ≫
        passMap X ((OppEnd.monoidal k (evalModule k A)).tensorObj Y Y') ≫
        (OppEnd.monoidal k (evalModule k A)).assocApp Y Y' (sharpObj X)).hom.trans.app m ≅
      ((OppEnd.monoidal k (evalModule k A)).tensorHom (passMap X Y) (𝟙 Y') ≫
        (OppEnd.monoidal k (evalModule k A)).assocApp Y (sharpObj X) Y' ≫
        (OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 Y) (passMap X Y')).hom.trans.app m :=
  (λ_ _ ≪≫ ρ_ _) ≪≫
    (readComp (OppEnd.readRight k (evalModule k A) (passMap X Y) Y' m)
      (λ_ _ ≪≫ OppEnd.readLeft k (evalModule k A) Y (passMap X Y') m)).symm

/-- The components of `passSplit`, from those of `passCompositeIso`. -/
theorem passSplitApp_hom (m : M) :
    (passSplitApp X Y Y' m).hom = (passCompositeIso X Y Y' ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (tensorLeftIso Y (passMap X Y')).symm) ≪≫
        whiskerRightIso (tensorRightIso (passMap X Y) Y').symm _).hom.1.as.app m :=
  core_passSplitApp (Q := M) (OppEnd.readRight k (evalModule k A) (passMap X Y) Y' m)
    (OppEnd.readLeft k (evalModule k A) Y (passMap X Y') m) (core_compWhiskerId (Q := M) (ρ_ _).inv)

/-- **Passing a composite of two module 2-functors.** -/
def passSplit : MonoidalityCell (OppEnd.monoidal k (evalModule k A)).toTensorAssociator
    (fun Y ↦ passMap X Y) Y Y' :=
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk (fun m ↦ passSplitApp X Y Y' m)
      fun x ↦ naturality_of_app _ (passSplitApp_hom X Y Y') x)
    (isModuleModification_of_app _ (passSplitApp_hom X Y Y')))

end FurtherProofs.EmergentFermions

end
