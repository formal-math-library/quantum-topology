/-
The actions of three objects are joined coherently.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.JoinLaw.Natural
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.ComparisonSquares
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.PairOver
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.TidyAssociator
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor.Cores
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.Components
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PairPassTransformation

/-!
# Joining three actions

Let `M` be a module 2-category over `C`. The actions of `a`, `b` and `c` can be joined by starting
with the first two or with the last two. Both agree up to an isomorphism of module transformations
over the endofunctors of `M`.

* `FurtherProofs.EmergentFermions.joinPass`: the isomorphism.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open HigherFusion.ModuleTwoFunctor (postTransformation preTransformation assocTransformationInv
  assocχIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- The units of three equivalences, with the first two images merged. -/
theorem core_mergeUnits {D : Type u₁} [Bicategory.{w₁, v₁} D] (T : D ⥤ᵖ Q) {a : Q} {b c d : D}
    {z₂ : b ⟶ c} {w₂ : c ⟶ b} {z₃ : c ⟶ d} {w₃ : d ⟶ c} {x : T.obj d ⟶ a} {y : a ⟶ T.obj d}
    (η₂ : 𝟙 b ≅ z₂ ≫ w₂) (η₃ : 𝟙 c ≅ z₃ ≫ w₃) (η₁ : 𝟙 (T.obj d) ≅ x ≫ y) :
    (pasteUnit (T.mapUnitIso η₂) (pasteUnit (T.mapUnitIso η₃) η₁)).hom ≫
        (whiskerRightIso (T.mapComp z₂ z₃) x ≪≫ α_ _ _ _).symm.hom ▷
          ((y ≫ T.map w₃) ≫ T.map w₂) ≫
        (T.map (z₂ ≫ z₃) ≫ x) ◁
          (whiskerLeftIso y (T.mapComp w₃ w₂) ≪≫ (α_ _ _ _).symm).symm.hom =
      (pasteUnit (T.mapUnitIso (pasteUnit η₂ η₃)) η₁).hom := by
  have h := mapUnitIso_pasteUnit T η₂ η₃
  have h' : (T.mapUnitIso (pasteUnit η₂ η₃)).hom =
      (pasteUnit (T.mapUnitIso η₂) (T.mapUnitIso η₃)).hom ≫
        (T.map z₂ ≫ T.map z₃) ◁ (T.mapComp w₃ w₂).inv ≫
          (T.mapComp z₂ z₃).inv ▷ T.map (w₃ ≫ w₂) := by
    rw [← h]
    simp
  have e : (pasteUnit (T.mapUnitIso (pasteUnit η₂ η₃)) η₁).hom =
      (T.mapUnitIso (pasteUnit η₂ η₃)).hom ⊗≫ T.map (z₂ ≫ z₃) ◁ η₁.hom ▷ T.map (w₃ ≫ w₂) ⊗≫
        𝟙 _ := by
    generalize T.mapUnitIso (pasteUnit η₂ η₃) = ζ
    simp only [pasteUnit, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  rw [e, h']
  generalize T.mapUnitIso η₂ = ζ₂
  generalize T.mapUnitIso η₃ = ζ₃
  simp only [pasteUnit, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  symm
  calc
    _ = 𝟙 _ ⊗≫ ζ₂.hom ⊗≫ T.map z₂ ◁ ζ₃.hom ▷ T.map w₂ ⊗≫
          (T.map z₂ ≫ T.map z₃) ◁ (T.mapComp w₃ w₂).inv ⊗≫
          ((T.mapComp z₂ z₃).inv ▷ (𝟙 _ ≫ T.map (w₃ ≫ w₂)) ≫
            T.map (z₂ ≫ z₃) ◁ η₁.hom ▷ T.map (w₃ ≫ w₂)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ζ₂.hom ⊗≫ T.map z₂ ◁ ζ₃.hom ▷ T.map w₂ ⊗≫
          (T.map z₂ ≫ T.map z₃) ◁ (𝟙 _ ◁ (T.mapComp w₃ w₂).inv ≫ η₁.hom ▷ T.map (w₃ ≫ w₂)) ⊗≫
          (T.mapComp z₂ z₃).inv ▷ (x ≫ y ≫ T.map (w₃ ≫ w₂)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ ζ₂.hom ⊗≫ T.map z₂ ◁ ζ₃.hom ▷ T.map w₂ ⊗≫
          (T.map z₂ ≫ T.map z₃) ◁ η₁.hom ▷ (T.map w₃ ≫ T.map w₂) ⊗≫
          ((T.map z₂ ≫ T.map z₃) ◁ (x ≫ y) ◁ (T.mapComp w₃ w₂).inv ≫
          (T.mapComp z₂ z₃).inv ▷ ((x ≫ y) ≫ T.map (w₃ ≫ w₂))) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

/-- A unit next to identities of its ends. -/
theorem core_unitRefl {a b : Q} {x : a ⟶ b} {y : b ⟶ a} (η : 𝟙 a ≅ x ≫ y) :
    η.hom ≫ (Iso.refl x).hom ▷ y ≫ x ◁ (Iso.refl y).hom = η.hom := by
  simp

/-- The first square can be replaced by an equal one. -/
theorem core_inverseCongr {a b p q : Q} {u : a ⟶ p} {x' : p ⟶ q} {x : a ⟶ b} {v : b ⟶ q}
    {y : b ⟶ a} {y' : q ⟶ p} {η : 𝟙 a ≅ x ≫ y} {η' : 𝟙 p ≅ x' ≫ y'} {n n' : u ≫ x' ≅ x ≫ v}
    {Z : v ≫ y' ≅ y ≫ u} (h : IsInverseSquare η η' n Z) (e : n' = n) :
    IsInverseSquare η η' n' Z := by
  subst e
  exact h

/-- A conjugation of the first square as one of the second. -/
theorem core_legsConjSquare {a b a' b' : Q} {x y : a ⟶ b} {x' : a' ⟶ b'} {u u₂ : a ⟶ a'}
    {v v₂ : b ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ y ≫ v₂} {s : u ⟶ u₂} {t : v ⟶ v₂}
    (ε : y ≅ x) (h : LegsComm (conjSquare n ε.symm (Iso.refl x')) m s t) :
    LegsComm n (conjSquare m ε (Iso.refl x')) s t := by
  simp only [LegsComm, conjSquare, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Iso.refl_inv, whiskerLeft_id, Category.id_comp, Category.assoc] at h ⊢
  rw [reassoc_of% h, whisker_exchange, inv_hom_whiskerRight_assoc]

/-- The square of an identity at an identity, with its leg read. -/
theorem core_legsFirst {a b : Q} {x y : a ⟶ b} {j i : a ⟶ a} {r : j ≅ i} {e : i ⟶ 𝟙 a}
    {n : j ≫ x ≅ y ≫ 𝟙 b} {m : 𝟙 a ≫ x ≅ y ≫ 𝟙 b} (h : LegsComm n m (r.hom ≫ e) (𝟙 (𝟙 b))) :
    LegsComm (whiskerRightIso r.symm x ≪≫ n) m e (𝟙 (𝟙 b)) := by
  simp only [LegsComm, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeft_id,
    Category.comp_id, comp_whiskerRight] at h ⊢
  simp [← h]

/-- The image of a left unitor with an identity behind. -/
theorem core_mapUnitorLeg {D : Type u₁} [Bicategory.{w₁, v₁} D] (T : D ⥤ᵖ Q) {a b : D} (f : a ⟶ b) :
    T.map₂ (λ_ f).hom = (T.mapComp (𝟙 a) f).hom ≫ ((T.mapId a).hom ▷ T.map f ≫
      𝟙 (T.obj a) ◁ 𝟙 (T.map f)) ≫ (λ_ (T.map f)).hom := by
  simp [T.map₂_left_unitor]

/-- A left unitor between identities. -/
theorem core_unitorLeg {a b : Q} (f : a ⟶ b) :
    𝟙 (𝟙 a ≫ f) ≫ (𝟙 (𝟙 a) ▷ f ≫ 𝟙 a ◁ 𝟙 f) ≫ (λ_ f).hom = (λ_ f).hom := by
  simp

/-- A cell with a unit in front, read. -/
theorem core_joinPassApp {a b c d : Q} {p p' : a ⟶ b} {q : b ⟶ c} {u u' : a ⟶ d} {v : d ⟶ c}
    (ρ₁ : p' ≅ p) (J : p ≫ q ≅ u ≫ v) (ρ₂ : u' ≅ u) :
    (whiskerRightIso ρ₁ q ≪≫ (J ≪≫ (λ_ (u ≫ v)).symm) ≪≫
        (readComp (Iso.refl (𝟙 a)) (readComp ρ₂ (Iso.refl v))).symm).hom =
      (whiskerRightIso ρ₁ q ≪≫ J ≪≫
        (readComp (Iso.refl (𝟙 a)) (whiskerRightIso ρ₂ v) ≪≫ λ_ (u ≫ v)).symm).hom := by
  simp [readComp]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]

/-- The square of the restriction of the join. -/
theorem isInverseSquare_prePairPass (F : LinearModuleEnd k A) (a b : C)
    {P : ModuleTwoFunctor (evalModule k A) (evalModule k A)} {m : M}
    {e : P.obj (F.1.obj m) ⟶ F.1.obj (P.obj m)} (η : 𝟙 _ ≅ e ≫ P.χApp F m) :
    IsInverseSquare
      (pasteUnit ((A.actBy a).mapUnitIso ((A.actBy b).mapUnitIso η))
        (pasteUnit ((A.actBy a).mapUnitIso (backUnit F b (P.obj m)))
          (backUnit F a (A.actObj b (P.obj m)))))
      (pasteUnit ((A.actBy (MC.tensorObj a b)).mapUnitIso η)
        (backUnit F (MC.tensorObj a b) (P.obj m)))
      (pasteNat (assocInvIdNat A a b e).symm (liftCell F.1 a b (P.obj m)))
      (actionSquare (preTransformation P (pairPass k A a b).hom) F m) := by
  rw [actionSquare_pre, ← Pseudofunctor.mapUnitIso_comp (A.actBy b) (A.actBy a) η]
  exact IsInverseSquare.paste (isInverseSquare_naturality (pairTrans A a b) η)
    (isInverseSquare_pairPass F a b (P.obj m))

/-- The units of three exchanges with the action. -/
abbrev tripleUnit (F : LinearModuleEnd k A) (a b c : C) (m : M) :=
  pasteUnit ((A.actBy a).mapUnitIso (pasteUnit ((A.actBy b).mapUnitIso (backUnit F c m))
    (backUnit F b (A.actObj c m)))) (backUnit F a (A.actObj b (A.actObj c m)))

/-- The square of joining the first two first. -/
theorem isInverseSquare_joinFirst (F : LinearModuleEnd k A) (a b c : C) (m : M) :
    IsInverseSquare (tripleUnit k A F a b c m)
      (backUnit F (MC.tensorObj a (MC.tensorObj b c)) m)
      (F.1.toPseudofunctor.compOver (liftAt F.1 a b (F.1.χApp c m))
        (F.1.toPseudofunctor.compOver (liftCell F.1 (MC.tensorObj a b) c m)
          (FarTopology.Fusion.passNat F.1 (MC.assocApp a b c) m)))
      (conjSquare (actionSquare (preTransformation (actPassFunctor k A c) (pairPass k A a b).hom ≫
            (pairPass k A (MC.tensorObj a b) c).hom ≫ actPassMap (MC.assocApp a b c)) F m)
        (assocχIso (actPassFunctor k A c) (actPassFunctor k A b) (actPassFunctor k A a) F m).symm
        (Iso.refl _)) := by
  have h₁ := isInverseSquare_prePairPass k A F a b (P := actPassFunctor k A c) (backUnit F c m)
  have h₂ : IsInverseSquare _ _ _ (actionSquare (pairPass k A (MC.tensorObj a b) c).hom F m) :=
    isInverseSquare_pairPass F (MC.tensorObj a b) c m
  have h₃ := isInverseSquare_compOver (θ' := actPassMap (MC.assocApp a b c)) F h₂
    (isInverseSquare_actPassComparison (MC.assocApp a b c) F m)
  have h₄ := isInverseSquare_compOver
    (θ := preTransformation (actPassFunctor k A c) (pairPass k A a b).hom)
    (θ' := (pairPass k A (MC.tensorObj a b) c).hom ≫ actPassMap (MC.assocApp a b c)) F h₁ h₃
  have h₅ := h₄.conj (endSplit F.1 a b (F.1.χApp c m)) (Iso.refl _)
    (assocχIso (actPassFunctor k A c) (actPassFunctor k A b) (actPassFunctor k A a) F m).symm
    (Iso.refl _) (ξ := tripleUnit k A F a b c m)
    (ξ' := backUnit F (MC.tensorObj a (MC.tensorObj b c)) m)
    (core_mergeUnits (A.actBy a) ((A.actBy b).mapUnitIso (backUnit F c m))
      (backUnit F b (A.actObj c m)) (backUnit F a (A.actObj b (A.actObj c m))))
    (core_unitRefl (Q := M) _)
  have e := (compOver_conjSquare (F := F.1.toPseudofunctor)
    (pasteNat (assocInvIdNat A a b (F.1.χApp c m)).symm (liftCell F.1 a b (A.actObj c m)))
    (F.1.toPseudofunctor.compOver (liftCell F.1 (MC.tensorObj a b) c m)
      (FarTopology.Fusion.passNat F.1 (MC.assocApp a b c) m))
    (endSplit F.1 a b (F.1.χApp c m)) (Iso.refl _) (Iso.refl _))
  rw [conjSquare_refl, ← liftAt_eq] at e
  exact core_inverseCongr (Q := M) h₅ e

/-- The square of joining the last two first. -/
theorem isInverseSquare_joinLast (F : LinearModuleEnd k A) (a b c : C) (m : M) :
    IsInverseSquare (tripleUnit k A F a b c m)
      (backUnit F (MC.tensorObj a (MC.tensorObj b c)) m)
      (F.1.toPseudofunctor.compOver (actSquare F.1 (𝟙 a) (liftCell F.1 b c m))
        (liftCell F.1 a (MC.tensorObj b c) m))
      (actionSquare (postTransformation (pairPass k A b c).hom (actPassFunctor k A a) ≫
        (pairPass k A a (MC.tensorObj b c)).hom) F m) := by
  have h₁ : IsInverseSquare _ _ _ (actionSquare (pairPass k A b c).hom F m) :=
    isInverseSquare_pairPass F b c m
  have h₂ : IsInverseSquare _ _ _ (actionSquare (pairPass k A a (MC.tensorObj b c)).hom F m) :=
    isInverseSquare_pairPass F a (MC.tensorObj b c) m
  have h₃ := isInverseSquare_postTransformation (θ := (pairPass k A b c).hom) F a h₁
  have h₄ := isInverseSquare_compOver
    (θ := postTransformation (pairPass k A b c).hom (actPassFunctor k A a))
    (θ' := (pairPass k A a (MC.tensorObj b c)).hom) F h₃ h₂
  exact h₄

omit [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k] in
/-- The square of an inverse associativity changes the end. -/
theorem legsComm_actionSquare_assoc
    (P P' P'' : ModuleTwoFunctor (evalModule k A) (evalModule k A)) (F : LinearModuleEnd k A)
    (m : M) : LegsComm
      (actionSquare (assocTransformationInv P P' P'' : P.comp (P'.comp P'') ⟶ _) F m)
      (endSquare (assocχIso P P' P'' F m)) (F.1.mapId _).hom (𝟙 _) := by
  exact core_legsFirst (Q := M) (legsComm_assocInvSquare P P' P'' F m)

/-- Joining three commutes with the squares. -/
theorem legsComm_joinPass (F : LinearModuleEnd k A) (a b c : C) (m : M) :
    LegsComm
      (actionSquare (preTransformation (actPassFunctor k A c) (pairPass k A a b).hom ≫
        (pairPass k A (MC.tensorObj a b) c).hom ≫ actPassMap (MC.assocApp a b c)) F m)
      (actionSquare ((assocTransformationInv (actPassFunctor k A c) (actPassFunctor k A b)
          (actPassFunctor k A a) : (actPassFunctor k A c).comp
            ((actPassFunctor k A b).comp (actPassFunctor k A a)) ⟶ _) ≫
        postTransformation (pairPass k A b c).hom (actPassFunctor k A a) ≫
          (pairPass k A a (MC.tensorObj b c)).hom) F m)
      (F.1.map₂ (joinCell A a b c m ≪≫ (λ_ _).symm).hom)
      (joinCell A a b c (F.1.obj m) ≪≫ (λ_ _).symm).hom := by
  have h₁ := core_legsConjSquare (Q := M) _ (IsInverseSquare.legs
    (IsEquivalence.comp (Bicategory.isEquivalence_map (A.actBy a) (isEquivalence_pairEnd F b c m))
      (F.1.isEquivalence_χApp a _))
    (isInverseSquare_joinFirst k A F a b c m)
    (isInverseSquare_joinLast k A F a b c m) (overCell_joinCell F.1 a b c m))
  have h₂ := (actionSquare_comp
    (assocTransformationInv (actPassFunctor k A c) (actPassFunctor k A b) (actPassFunctor k A a) :
      (actPassFunctor k A c).comp ((actPassFunctor k A b).comp (actPassFunctor k A a)) ⟶ _)
    (postTransformation (pairPass k A b c).hom (actPassFunctor k A a) ≫
      (pairPass k A a (MC.tensorObj b c)).hom) F m).comp
    (((legsComm_actionSquare_assoc k A (actPassFunctor k A c) (actPassFunctor k A b)
      (actPassFunctor k A a) F m).sqVPaste (LegsComm.refl _)).comp
        (legsComm_endSquare_sqVPaste _ _))
  have h₃ := h₂.of_eq (core_mapUnitorLeg F.1.toPseudofunctor _).symm (core_unitorLeg (Q := M) _)
  have h₄ := h₁.comp (LegsComm.inv (F.1.map₂Iso (λ_ _)) (λ_ _) h₃)
  exact h₄.of_eq (F.1.map₂_comp _ _).symm rfl

/-- Joining three as a module modification. -/
def joinPassCore (a b c : C) :
    preTransformation (actPassFunctor k A c) (pairPass k A a b).hom ≫
        (pairPass k A (MC.tensorObj a b) c).hom ≫ actPassMap (MC.assocApp a b c) ≅
      (assocTransformationInv (actPassFunctor k A c) (actPassFunctor k A b)
          (actPassFunctor k A a) : (actPassFunctor k A c).comp
            ((actPassFunctor k A b).comp (actPassFunctor k A a)) ⟶ _) ≫
        postTransformation (pairPass k A b c).hom (actPassFunctor k A a) ≫
          (pairPass k A a (MC.tensorObj b c)).hom :=
  ModuleTwoFunctor.isoMk (Pseudofunctor.StrongTrans.isoMk
    (fun m => joinCell A a b c m ≪≫ (λ_ _).symm) fun {m m'} g => by
      simp only [ModuleTwoFunctor.comp_trans, naturality_comp_eq_pasteNat]
      exact (squareComm_joinCell_id A a b c g).comp (SquareComm.leftUnitor_inv _))
    ((isModuleModification_iff _).2 fun F m => legsComm_joinPass k A F a b c m)

open TensorComparison

/-- The associativity cells, at an object. -/
def joinPassApp (a b c : C) (m : M) :
    ((OppEnd.monoidal k (evalModule k A)).tensorHom (pairPass k A a b) (𝟙 ((comm k A).obj c)) ≫
        pairPass k A (MC.tensorObj a b) c ≫
          (comm k A).map (MC.assocApp a b c)).hom.trans.app m ≅
      ((OppEnd.monoidal k (evalModule k A)).assocApp ((comm k A).obj a) ((comm k A).obj b)
          ((comm k A).obj c) ≫
        (OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 ((comm k A).obj a)) (pairPass k A b c) ≫
          pairPass k A a (MC.tensorObj b c)).hom.trans.app m :=
  whiskerRightIso (OppEnd.readRight k (evalModule k A) (pairPass k A a b) ((comm k A).obj c) m) _ ≪≫
    joinCell A a b c m ≪≫
    (readComp (OppEnd.readAssoc k (evalModule k A) ((comm k A).obj a) ((comm k A).obj b)
        ((comm k A).obj c) m)
      (whiskerRightIso (OppEnd.readLeft k (evalModule k A) ((comm k A).obj a)
        (pairPass k A b c) m) _) ≪≫ λ_ _).symm

/-- The associativity cells as isomorphisms of module transformations. -/
def joinPassIso (a b c : C) :
    ((OppEnd.monoidal k (evalModule k A)).tensorHom (pairPass k A a b) (𝟙 ((comm k A).obj c)) ≫
        pairPass k A (MC.tensorObj a b) c ≫ (comm k A).map (MC.assocApp a b c)).hom ≅
      ((OppEnd.monoidal k (evalModule k A)).assocApp ((comm k A).obj a) ((comm k A).obj b)
          ((comm k A).obj c) ≫
        (OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 ((comm k A).obj a)) (pairPass k A b c) ≫
          pairPass k A a (MC.tensorObj b c)).hom :=
  assocTidyIso (pairPass k A a b).hom (pairPass k A b c).hom (pairPass k A a (MC.tensorObj b c)).hom
    (joinPassCore k A a b c)

/-- Their components. -/
theorem joinPassIso_app (a b c : C) (m : M) :
    (joinPassIso k A a b c).hom.1.as.app m = (joinPassApp k A a b c m).hom :=
  (congrArg Iso.hom (componentIso_assocTidyIso (pairPass k A a b).hom (pairPass k A b c).hom
    (pairPass k A a (MC.tensorObj b c)).hom (joinPassCore k A a b c) m)).trans
      (core_joinPassApp (Q := M) _ (joinCell A a b c m) (ρ_ _))

/-- **The associativity cells of the action as a monoidal homomorphism.** -/
def joinPass (a b c : C) : AssocCell (S := MC.toTensorAssociator)
    (S' := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator) (pairPassEquivalence k A).hom
    a b c :=
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk (fun m => joinPassApp k A a b c m)
      fun g => naturality_of_app (joinPassIso k A a b c).hom.1
        (fun m => (joinPassIso_app k A a b c m).symm) g)
    (isModuleModification_of_app (joinPassIso k A a b c).hom
      fun m => (joinPassIso_app k A a b c m).symm))

end FurtherProofs.EmergentFermions

end
