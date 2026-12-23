/-
The squares of module transformations over the endofunctors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ComparisonAssociativity

/-!
# Module transformations over the endofunctors as squares

The endofunctors of a module 2-category act on it by evaluation. A transformation `θ : P ⟶ Q` of
module 2-functors over this action has squares `G (θ m) ≫ χ ≅ χ ≫ θ (G m)`. They are natural in the
object `m` and in the endofunctor `G`, and pasted at composites of endofunctors. The squares of
composites, images and restrictions of transformations are pasted as well, and a modification is a
module modification exactly if it commutes with them.

* `FurtherProofs.EmergentFermions.actionSquare`: the squares.
* `FurtherProofs.EmergentFermions.isModuleModification_iff`: module modifications.
* `FurtherProofs.EmergentFermions.actionSquare_comp`,
  `FurtherProofs.EmergentFermions.actionSquare_post`,
  `FurtherProofs.EmergentFermions.actionSquare_pre`: composites, images and restrictions.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open HigherFusion.ModuleTwoFunctor (postTransformation preTransformation)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- A 2-morphism commutes with two comparisons if and only if it does with their squares. -/
theorem core_modification_iff {a b c d : Q} {f f' : a ⟶ b} {q : b ⟶ c} {p : a ⟶ d}
    {t t' : d ⟶ c} (κ : p ≫ t ≅ (f ≫ 𝟙 b) ≫ q) (κ' : p ≫ t' ≅ (f' ≫ 𝟙 b) ≫ q) (η : f ⟶ f')
    (ξ : t ⟶ t') :
    p ◁ ξ ≫ κ'.hom = κ.hom ≫ (η ▷ 𝟙 b ≫ f' ◁ 𝟙 (𝟙 b)) ▷ q ↔
      LegsComm (whiskerRightIso (ρ_ f).symm q ≪≫ κ.symm) (whiskerRightIso (ρ_ f').symm q ≪≫ κ'.symm)
        η ξ := by
  have e : η ▷ q ≫ (ρ_ f').inv ▷ q = (ρ_ f).inv ▷ q ≫ (η ▷ 𝟙 b ≫ f' ◁ 𝟙 (𝟙 b)) ▷ q := by
    simp
  simp only [LegsComm, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% e, cancel_epi, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact eq_comm

/-- The square of a composite is pasted. -/
theorem core_actionSquareComp {a b c a' b' c' : Q} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} {x : a ⟶ a'}
    {y : b ⟶ b'} {z : c ⟶ c'} {t : a' ⟶ b'} {t' : b' ⟶ c'} (μ : h ≅ f ≫ g)
    (κ : x ≫ t ≅ (f ≫ 𝟙 b) ≫ y) (κ' : y ≫ t' ≅ (g ≫ 𝟙 c) ≫ z)
    (κ₂ : x ≫ t ≫ t' ≅ (h ≫ 𝟙 c) ≫ z) (r : (f ≫ 𝟙 b) ≫ g ≫ 𝟙 c ⟶ h ≫ 𝟙 c)
    (hr : r ≫ (ρ_ h).hom ≫ μ.hom = (ρ_ f).hom ▷ (g ≫ 𝟙 c) ≫ f ◁ (ρ_ g).hom)
    (h₂ : κ₂.hom = (pasteNat κ κ').hom ≫ r ▷ z) :
    LegsComm (whiskerRightIso (ρ_ h).symm z ≪≫ κ₂.symm)
      (sqVPaste (whiskerRightIso (ρ_ f).symm y ≪≫ κ.symm)
        (whiskerRightIso (ρ_ g).symm z ≪≫ κ'.symm)) μ.hom (𝟙 _) := by
  let R : (f ≫ 𝟙 b) ≫ g ≫ 𝟙 c ≅ h ≫ 𝟙 c :=
    whiskerRightIso (ρ_ f) (g ≫ 𝟙 c) ≪≫ whiskerLeftIso f (ρ_ g) ≪≫ μ.symm ≪≫ (ρ_ h).symm
  have er : r = R.hom := by
    rw [← cancel_mono ((ρ_ h).hom ≫ μ.hom), hr]
    simp [R]
  obtain rfl : κ₂ = pasteNat κ κ' ≪≫ whiskerRightIso R z :=
    Iso.ext (h₂.trans (congrArg (fun r ↦ _ ≫ r ▷ z) er))
  simp only [LegsComm, R, sqVPaste, pasteNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv]
  bicategory

/-- Merging two 1-morphisms next to identities. -/
theorem core_mergeIds {P : Type u₁} [Bicategory.{w₁, v₁} P] (F : P ⥤ᵖ Q) {a b c : P} (x : a ⟶ b)
    (y : b ⟶ c) {i : x ≫ y ⟶ x ≫ y} (hi : i = 𝟙 _) :
    ((middleComp (F := F) (F' := F) (x := x) (ρ_ (F.map y) ≪≫ (λ_ _).symm) (𝟙 (F.obj c))).inv ≫
        F.map₂ i ▷ (𝟙 _ ≫ 𝟙 _) ≫ F.map (x ≫ y) ◁ (λ_ (𝟙 (F.obj c))).hom) ≫
        (ρ_ (F.map (x ≫ y))).hom ≫ (F.mapComp x y).hom =
      (ρ_ (F.map x)).hom ▷ (F.map y ≫ 𝟙 _) ≫ F.map x ◁ (ρ_ (F.map y)).hom := by
  subst hi
  rw [Category.assoc, Iso.inv_comp_eq]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, F.map₂_id]
  bicategory

/-- The square of an image. -/
theorem core_actionSquarePost {P : Type u₁} [Bicategory.{w₁, v₁} P] (F : P ⥤ᵖ Q) {a b c d : P}
    {a' d' : Q} {u : a' ⟶ d'} {x' : a' ⟶ F.obj a} {x : d' ⟶ F.obj b} {p : a ⟶ d} {t : d ⟶ c}
    {f : a ⟶ b} {y : b ⟶ c} (κ : p ≫ t ≅ (f ≫ 𝟙 b) ≫ y)
    (N : (u ≫ 𝟙 d') ≫ x ≅ x' ≫ F.map (f ≫ 𝟙 b)) :
    whiskerRightIso (ρ_ u).symm (x ≫ F.map y) ≪≫
        (α_ _ _ _ ≪≫ whiskerLeftIso x' ((F.mapComp _ _).symm ≪≫ F.map₂Iso κ ≪≫ F.mapComp _ _) ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso N.symm (F.map y) ≪≫ α_ _ _ _).symm =
      pasteNat (whiskerRightIso (ρ_ u).symm x ≪≫ N ≪≫ whiskerLeftIso x' (F.map₂Iso (ρ_ f)))
        (F.mapSquare (whiskerRightIso (ρ_ f).symm y ≪≫ κ.symm)) := by
  have e : (F.mapSquare (whiskerRightIso (ρ_ f).symm y ≪≫ κ.symm)).hom =
      F.map₂ (ρ_ f).inv ▷ F.map y ≫ (F.mapComp _ y).inv ≫ F.map₂ κ.inv ≫ (F.mapComp p t).hom := by
    simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, F.map₂_whisker_right, Category.assoc,
      Iso.inv_hom_id_assoc]
  ext
  simp only [pasteNat, Iso.trans_hom, whiskerLeftIso_hom, e, Iso.trans_inv, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv]
  calc
    _ = 𝟙 _ ⊗≫ N.hom ▷ F.map y ⊗≫ x' ◁ (F.map₂ ((ρ_ f).hom ≫ (ρ_ f).inv) ▷ F.map y ≫
          (F.mapComp _ y).inv ≫ F.map₂ κ.inv ≫ (F.mapComp p t).hom) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, F.map₂_id]; bicategory
    _ = _ := by rw [F.map₂_comp]; bicategory

/-- The square of a restriction. -/
theorem core_actionSquarePre {a b c d a' b' : Q} {f : a ⟶ b} {y : b ⟶ c} {x : a ⟶ d} {t : d ⟶ c}
    {z : c ⟶ a'} {z' : d ⟶ b'} {t' : b' ⟶ a'} (κ : x ≫ t ≅ (f ≫ 𝟙 b) ≫ y) (N : z' ≫ t' ≅ t ≫ z) :
    whiskerRightIso (ρ_ f).symm (y ≫ z) ≪≫ (α_ x z' t' ≪≫ whiskerLeftIso x N ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso κ z ≪≫ α_ _ _ _).symm =
      pasteNat (whiskerRightIso (ρ_ f).symm y ≪≫ κ.symm) N.symm := by
  ext
  simp [pasteNat]

end Plain

open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  {P Q R : ModuleTwoFunctor (evalModule k A) (evalModule k A)}

/-- The square of a module transformation with an endofunctor, at an object. -/
abbrev actionSquare (θ : P ⟶ Q) (G : LinearModuleEnd k A) (m : M) :
    G.1.map (θ.trans.app m) ≫ Q.χApp G m ≅ P.χApp G m ≫ θ.trans.app (G.1.obj m) :=
  comparisonSquare (t := θ.trans) θ.comparison G m

/-- A modification is a module modification if and only if it commutes with the squares. -/
theorem isModuleModification_iff {θ θ' : P ⟶ Q} (Γ : θ.trans ⟶ θ'.trans) :
    ModuleTwoFunctor.Transformation.IsModuleModification Γ ↔
      ∀ (G : LinearModuleEnd k A) (m : M), LegsComm (actionSquare θ G m) (actionSquare θ' G m)
        (G.1.map₂ (Γ.as.app m)) (Γ.as.app (G.1.obj m)) :=
  forall_congr' fun G ↦ forall_congr' fun m ↦ core_modification_iff (Q := M) (θ.comparison G m)
    (θ'.comparison G m) (G.1.map₂ (Γ.as.app m)) (Γ.as.app (G.1.obj m))

/-- The square of a composite is pasted from those of the factors. -/
theorem actionSquare_comp (θ : P ⟶ Q) (θ' : Q ⟶ R) (G : LinearModuleEnd k A) (m : M) :
    LegsComm (actionSquare (θ ≫ θ') G m) (sqVPaste (actionSquare θ G m) (actionSquare θ' G m))
      (G.1.mapComp (θ.trans.app m) (θ'.trans.app m)).hom (𝟙 _) :=
  core_actionSquareComp (Q := M) (G.1.mapComp (θ.trans.app m) (θ'.trans.app m))
    (θ.comparison G m) (θ'.comparison G m) ((θ ≫ θ').comparison G m) _
    (core_mergeIds (P := M) (Q := M) G.1.toPseudofunctor _ _ rfl)
    (ModuleTwoFunctor.comp_comparison_hom θ θ' G m)

/-- The square of the image of a module transformation. -/
theorem actionSquare_post (θ : P ⟶ Q) (H : ModuleTwoFunctor (evalModule k A) (evalModule k A))
    (G : LinearModuleEnd k A) (m : M) :
    actionSquare (postTransformation θ H) G m =
      pasteNat (exchangeNat H G (θ.trans.app m))
        (H.toPseudofunctor.mapSquare (actionSquare θ G m)) :=
  core_actionSquarePost (P := M) (Q := M) H.toPseudofunctor (θ.comparison G m) _

/-- The square of the restriction of a module transformation. -/
theorem actionSquare_pre (H : ModuleTwoFunctor (evalModule k A) (evalModule k A)) (θ : P ⟶ Q)
    (G : LinearModuleEnd k A) (m : M) :
    actionSquare (preTransformation H θ) G m =
      pasteNat (actionSquare θ G (H.obj m)) (θ.trans.naturality (H.χApp G m)).symm :=
  core_actionSquarePre (Q := M) (θ.comparison G (H.obj m)) _

variable (θ : P ⟶ Q)

/-- The squares are natural in the object. -/
theorem actionSquare_naturality (G : LinearModuleEnd k A) {m m' : M} (x : m ⟶ m') :
    SquareComm (pasteNat (G.1.toPseudofunctor.mapSquare (θ.trans.naturality x)) (exchangeNat Q G x))
      (pasteNat (exchangeNat P G x) (θ.trans.naturality (G.1.map x)))
      (actionSquare θ G m).hom (actionSquare θ G m').hom :=
  ((comparisonNatural_iff (t := θ.trans) θ.comparison).1 θ.comparison_naturality).1 G x

/-- The squares are natural in the endofunctor. -/
theorem actionSquare_exchangeSquare {G G' : LinearModuleEnd k A} (η : G ⟶ G') (m : M) :
    SquareComm (pasteNat (η.hom.trans.naturality (θ.trans.app m)) (actionSquare θ G' m))
      (pasteNat (actionSquare θ G m) (θ.trans.naturality (η.hom.trans.app m)).symm)
      (exchangeSquare P η m).hom (exchangeSquare Q η m).hom :=
  SquareComm.inv (exchangeSquare P η m).symm (exchangeSquare Q η m).symm
    (SquareComm.transpose _ _ _ _ (actionSquare θ G m) (actionSquare θ G' m)
      (((comparisonNatural_iff (t := θ.trans) θ.comparison).1 θ.comparison_naturality).2 η m))

/-- The squares at a composite are pasted. -/
theorem actionSquare_split (G H : LinearModuleEnd k A) (m : M) :
    SquareComm (actionSquare θ ((OppEnd.monoidal k A).tensorObj G H) m)
      (pasteNat (G.1.toPseudofunctor.mapSquare (actionSquare θ H m))
        (actionSquare θ G (H.1.obj m)))
      (exchangeSplit P G H m).hom (exchangeSplit Q G H m).hom :=
  (comparisonAssoc_iff (t := θ.trans) θ.comparison).1 θ.assoc_axiom G H m

end FurtherProofs.EmergentFermions

end
