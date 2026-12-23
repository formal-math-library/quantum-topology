/-
Passing a half-braided endofunctor is natural in the module 2-functor.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionSquareTensor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.Components
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.Pass

/-!
# Passing a half-braided endofunctor is natural

A half-braided endofunctor passes the module 2-functors over the endofunctors. A module
transformation between two of these module 2-functors has a square with the half-braided
endofunctor, and these squares make passing natural.

* `FurtherProofs.EmergentFermions.passNat`: passing is natural.
* `FurtherProofs.EmergentFermions.reads_passNat`: its components are the squares.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open HigherFusion.ModuleTwoFunctor (postTransformation preTransformation)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- The image of a square between composition constraints is the image of its 2-morphism. -/
theorem core_mapSquareConj {P : Type u₁} [Bicategory.{w₁, v₁} P] (F : P ⥤ᵖ Q) {a b a' b' : P}
    {u : a ⟶ a'} {x' : a' ⟶ b'} {x : a ⟶ b} {v : b ⟶ b'} (n : u ≫ x' ≅ x ≫ v) :
    ((F.mapComp u x').hom ≫ (F.mapSquare n).hom) ≫ (F.mapComp x v).inv = F.map₂ n.hom := by
  simp [Pseudofunctor.mapSquare]

variable {a b c d : Q} {f : a ⟶ b} {h' : b ⟶ c} {h : a ⟶ d} {g g' : d ⟶ c}

/-- The component of `passNat` as a composite. -/
theorem core_passNatApp (l : g' ≅ g) (κ : h ≫ g ≅ (f ≫ 𝟙 b) ≫ h') {r : f ≫ 𝟙 b ⟶ f}
    (hr : r = (ρ_ f).hom) :
    (whiskerLeftIso h l ≪≫ κ).symm.hom =
      r ▷ h' ≫ (whiskerRightIso (ρ_ f).symm h' ≪≫ κ.symm).hom ≫ h ◁ l.inv := by
  subst hr
  simp

/-- A comparison between read legs reads as its square. -/
theorem core_readsPassNat (l : g' ≅ g) (κ : h ≫ g ≅ (f ≫ 𝟙 b) ≫ h') :
    Reads (whiskerLeftIso h l ≪≫ κ).symm.hom (readComp (ρ_ f) (Iso.refl h'))
      (readComp (Iso.refl h) l) (whiskerRightIso (ρ_ f).symm h' ≪≫ κ.symm).hom := by
  simp [Reads, readComp]

end Plain

open HigherFusion.LinearModuleEnd (cellApp)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (X : HalfBraided (LinearModuleEnd.monoidal k A)) {Y Y' : LinearModuleEnd k (evalModule k A)}
  (φ : Y ⟶ Y')

/-- The square by which a half-braided endofunctor passes a module 2-functor. -/
theorem actionSquare_passMap (Y : LinearModuleEnd k (evalModule k A)) (G : LinearModuleEnd k A)
    (m : M) :
    actionSquare (passMap X Y).hom G m = invertSquare (E := M) (passedSquare X Y.1 G m) :=
  comparisonSquare_passComparison X Y.1 G m

/-- The square of a transformation commutes with those of two passings. -/
theorem passSquare_comm (G : LinearModuleEnd k A) (m : M) :
    SquareComm
      (pasteNat (actionSquare (postTransformation φ.hom (sharpFunctor X)) G m)
        (actionSquare φ.hom X.obj (G.1.obj m)))
      (pasteNat (G.1.toPseudofunctor.mapSquare (actionSquare φ.hom X.obj m))
        (actionSquare (preTransformation (sharpFunctor X) φ.hom) G m))
      (actionSquare (passMap X Y).hom G m).inv (actionSquare (passMap X Y').hom G m).inv := by
  rw [actionSquare_post, actionSquare_pre, exchangeNat_sharpFunctor, actionSquare_passMap,
    actionSquare_passMap]
  have h₁ := SquareComm.associator_hom (C := M)
    ((X.braiding.app G).hom.trans.naturality (φ.hom.trans.app m))
    (X.obj.1.toPseudofunctor.mapSquare (actionSquare φ.hom G m))
    (actionSquare φ.hom X.obj (G.1.obj m))
  have h₂ := SquareComm.whiskerLeft (C := M)
    ((X.braiding.app G).hom.trans.naturality (φ.hom.trans.app m))
    (SquareComm.inv _ _ (actionSquare_split φ.hom X.obj G m))
  have h₃ := actionSquare_exchangeSquare φ.hom (X.braiding.app G) m
  have h₄ := SquareComm.whiskerRight (C := M) (actionSquare_split φ.hom G X.obj m)
    (φ.hom.trans.naturality (sharpApp X G m)).symm
  have h₅ := SquareComm.associator_hom (C := M)
    (G.1.toPseudofunctor.mapSquare (actionSquare φ.hom X.obj m))
    (actionSquare φ.hom G (X.obj.1.obj m)) (φ.hom.trans.naturality (sharpApp X G m)).symm
  exact (h₁.comp (h₂.comp (h₃.comp h₄))).comp h₅

/-- Passing is natural in the module 2-functor, for the image and the restriction of a module
transformation. -/
def passIso : postTransformation φ.hom (sharpFunctor X) ≫ (passMap X Y').hom ≅
    (passMap X Y).hom ≫ preTransformation (sharpFunctor X) φ.hom :=
  ModuleTwoFunctor.isoMk (Pseudofunctor.StrongTrans.isoMk (fun m ↦ actionSquare φ.hom X.obj m)
    fun x ↦ actionSquare_naturality φ.hom X.obj x) ((isModuleModification_iff _).2 fun G m ↦ by
      have h := LegsComm.of_transpose (D := M) (actionSquare (passMap X Y).hom G m)
        (actionSquare (passMap X Y').hom G m) (passSquare_comm X φ G m)
      have h₁ := actionSquare_comp (postTransformation φ.hom (sharpFunctor X))
        (passMap X Y').hom G m
      have h₂ := actionSquare_comp (passMap X Y).hom (preTransformation (sharpFunctor X) φ.hom) G m
      exact ((h₁.comp h).comp (LegsComm.inv (G.1.mapComp _ _) (Iso.refl _) h₂)).of_eq
        (core_mapSquareConj (P := M) (Q := M) G.1.toPseudofunctor (actionSquare φ.hom X.obj m))
        ((Category.comp_id _).trans (Category.id_comp _)))

/-- Passing is natural in the module 2-functor, at an object. -/
def passNatApp (m : M) :
    ((OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 (sharpObj X)) φ ≫
        passMap X Y').hom.trans.app m ≅
      (passMap X Y ≫ (OppEnd.monoidal k (evalModule k A)).tensorHom φ
        (𝟙 (sharpObj X))).hom.trans.app m :=
  (whiskerLeftIso _ (OppEnd.readRight k (evalModule k A) φ (sharpObj X) m) ≪≫
    φ.hom.comparison X.obj m).symm

/-- The components of `passNat`, from those of `passIso`. -/
theorem passNatApp_hom (m : M) :
    (passNatApp X φ m).hom = (whiskerRightIso (tensorLeftIso (sharpObj X) φ) _ ≪≫ passIso X φ ≪≫
      whiskerLeftIso _ (tensorRightIso φ (sharpObj X)).symm).hom.1.as.app m :=
  core_passNatApp (Q := M) (OppEnd.readRight k (evalModule k A) φ (sharpObj X) m)
    (φ.hom.comparison X.obj m) (tensorLeftIso_hom_app (sharpObj X) φ m)

/-- **Passing is natural in the module 2-functor.** -/
def passNat : (OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 (sharpObj X)) φ ≫ passMap X Y' ≅
    passMap X Y ≫ (OppEnd.monoidal k (evalModule k A)).tensorHom φ (𝟙 (sharpObj X)) :=
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk (fun m ↦ passNatApp X φ m)
      fun x ↦ naturality_of_app _ (passNatApp_hom X φ) x)
    (isModuleModification_of_app _ (passNatApp_hom X φ)))

/-- The naturality of passing reads as the square of the transformation. -/
theorem reads_passNat (m : M) :
    Reads (cellApp k (evalModule k A) (passNat X φ).hom m)
      (readComp (OppEnd.readLeft k (evalModule k A) (sharpObj X) φ m) (Iso.refl _))
      (readComp (Iso.refl _) (OppEnd.readRight k (evalModule k A) φ (sharpObj X) m))
      (actionSquare φ.hom X.obj m).hom :=
  core_readsPassNat (Q := M) (OppEnd.readRight k (evalModule k A) φ (sharpObj X) m)
    (φ.hom.comparison X.obj m)

end FurtherProofs.EmergentFermions

end
