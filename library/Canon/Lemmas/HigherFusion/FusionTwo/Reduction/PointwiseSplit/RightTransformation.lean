/-
The forgetful transformation of a pointwise split monad.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.RightSquare
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.SplitTransformation

/-!
# The forgetful transformation of a pointwise split monad

The forgetful 1-morphisms with the squares induced by those of `F` form a module transformation
back to `F`, the free transformation followed by it being the monad.

* `HigherFusion.ModuleTwoFunctor.PointwiseSplitting.ofSplit`: the transformation.
* `HigherFusion.ModuleTwoFunctor.PointwiseSplitting.splitIso`: the composite is the monad.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ActionData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C} {N : Type u₂}
  [Bicategory.{w₂, v₂} N] (A : ActionData MC N)

/-- Merging two 1-morphisms under an identity and then mapping. -/
abbrev mergeMap (x : C) {a b c : N} {u : a ⟶ b} {v : b ⟶ c} {w : a ⟶ c} (s : u ≫ v ⟶ w) :
    A.actHom (𝟙 x) u ≫ A.actHom (𝟙 x) v ⟶ A.actHom (𝟙 x) w :=
  (A.act.mapComp (𝟙 x ×ₘ u) (𝟙 x ×ₘ v)).inv ≫
    A.act.map₂ (f := (𝟙 x ≫ 𝟙 x) ×ₘ (u ≫ v)) (g := 𝟙 x ×ₘ w) ((λ_ (𝟙 x)).hom ×ₘ s)

/-- Merging and mapping is merging on the right and mapping. -/
theorem mergeMap_eq (x : C) {a b c : N} {u : a ⟶ b} {v : b ⟶ c} {w : a ⟶ c} (s : u ≫ v ⟶ w) :
    A.mergeMap x s = (A.mergeRight x u v).hom ≫
      A.act.map₂ (f := 𝟙 x ×ₘ (u ≫ v)) (g := 𝟙 x ×ₘ w) (𝟙 (𝟙 x) ×ₘ s) := by
  simp only [mergeRight, actComp, actHomIso, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Category.assoc, ← A.act.map₂_comp]
  refine congrArg (fun t => _ ≫ A.act.map₂ t) ?_
  exact Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm

variable {a₁ a₂ a₃ b₁ b₂ b₃ : N} {u₁ : a₁ ⟶ a₂} {u₂ : a₂ ⟶ a₃} {u : a₁ ⟶ a₃} {v₁ : b₁ ⟶ b₂}
  {v₂ : b₂ ⟶ b₃} {v : b₁ ⟶ b₃}

/-- The action carries squares pasted along ends to squares pasted along ends. -/
theorem legsComm_actNat_sqVPaste {x y : C} (f : x ⟶ y) {e₁ : a₁ ⟶ b₁} {e₂ : a₂ ⟶ b₂}
    {e₃ : a₃ ⟶ b₃} {n : u₁ ≫ e₂ ≅ e₁ ≫ v₁} {m : u₂ ≫ e₃ ≅ e₂ ≫ v₂} {k : u ≫ e₃ ≅ e₁ ≫ v}
    {s : u₁ ≫ u₂ ⟶ u} {t : v₁ ≫ v₂ ⟶ v} (h : LegsComm (sqVPaste n m) k s t) :
    LegsComm (sqVPaste (A.actNat (idNat f).symm n) (A.actNat (idNat f).symm m))
      (A.actNat (idNat f).symm k) (A.mergeMap x s) (A.mergeMap y t) := by
  let Q₁ : (𝟙 x ×ₘ u₁ : (x, a₁) ⟶ (x, a₂)) ≫ (f ×ₘ e₂) ≅ (f ×ₘ e₁) ≫ (𝟙 y ×ₘ v₁) :=
    Iso.prod (idNat f).symm n
  let Q₂ : (𝟙 x ×ₘ u₂ : (x, a₂) ⟶ (x, a₃)) ≫ (f ×ₘ e₃) ≅ (f ×ₘ e₂) ≫ (𝟙 y ×ₘ v₂) :=
    Iso.prod (idNat f).symm m
  let Q : (𝟙 x ×ₘ u : (x, a₁) ⟶ (x, a₃)) ≫ (f ×ₘ e₃) ≅ (f ×ₘ e₁) ≫ (𝟙 y ×ₘ v) :=
    Iso.prod (idNat f).symm k
  have hC : LegsComm (sqVPaste (idNat f).symm (idNat f).symm) (idNat f).symm
      (λ_ (𝟙 x)).hom (λ_ (𝟙 y)).hom := by
    simp only [LegsComm, sqVPaste, idNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
      Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have hQ : LegsComm (sqVPaste Q₁ Q₂) Q ((λ_ (𝟙 x)).hom ×ₘ s) ((λ_ (𝟙 y)).hom ×ₘ t) :=
    Prod.ext hC h
  exact (A.act.mapSquare_sqVPaste Q₁ Q₂).comp (A.act.mapSquare_legsComm hQ)

/-- The squares of the associativity at two identities paste. -/
theorem legsComm_assocIdNat_sqVPaste (x y : C) (s : u₁ ≫ u₂ ⟶ u) :
    LegsComm (sqVPaste (A.assocIdNat x y u₁) (A.assocIdNat x y u₂)) (A.assocIdNat x y u)
      (A.mergeMap (MC.tensorObj x y) s) (A.mergeMap x (A.mergeMap y s)) := by
  have h₁ : LegsComm (sqVPaste (A.assocIdNat x y u₁) (A.assocIdNat x y u₂))
      (A.assocIdNat x y (u₁ ≫ u₂)) (A.mergeRight (MC.tensorObj x y) u₁ u₂).hom
      (A.mergeRight₂ x y u₁ u₂).hom := A.assocIdNat_comp x y u₁ u₂
  have h := h₁.comp (A.assocIdNat_legsComm x y s)
  rw [mergeMap_eq, mergeMap_eq, mergeMap_eq]
  simp only [mergeRight₂, actHomIso, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
    at h
  rw [← A.act.map₂_comp] at h
  convert h using 3
  exact Prod.ext (Category.comp_id _).symm rfl

/-- The squares of the unit paste. -/
theorem legsComm_unitNat_sqVPaste (s : u₁ ≫ u₂ ⟶ u) :
    LegsComm (sqVPaste (A.unitNat u₁) (A.unitNat u₂)) (A.unitNat u)
      (A.mergeMap MC.tensorUnit.unit s) s := by
  have h₁ : LegsComm (sqVPaste (A.unitNat u₁) (A.unitNat u₂)) (A.unitNat (u₁ ≫ u₂))
      (A.mergeRight MC.tensorUnit.unit u₁ u₂).hom (𝟙 (u₁ ≫ u₂)) := by
    unfold LegsComm
    rw [A.unitNat_comp, whiskerLeft_id, Category.comp_id]
  have h₂ : LegsComm (A.unitNat (u₁ ≫ u₂)) (A.unitNat u)
      (A.act.map₂ (f := 𝟙 MC.tensorUnit.unit ×ₘ (u₁ ≫ u₂)) (g := 𝟙 MC.tensorUnit.unit ×ₘ u)
        (𝟙 (𝟙 MC.tensorUnit.unit) ×ₘ s)) s :=
    A.unit.hom.naturality_naturality s
  have h := h₁.comp h₂
  rw [Category.id_comp] at h
  rw [mergeMap_eq]
  exact h

end HigherFusion.ActionData

namespace HigherFusion.ModuleTwoFunctor.PointwiseSplitting

open Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F : ModuleTwoFunctor A B}
  {P : F ⟶ F} {μ : P ≫ P ⟶ P} {η : 𝟙 F ⟶ P} (S : PointwiseSplitting P μ η)
  [∀ a b : N, IsIdempotentComplete (a ⟶ b)]

/-- The square of the forgetful 1-morphisms at a 1-morphism exists. -/
theorem exists_rightNat {m m' : M} (x : m ⟶ m') :
    ∃ n : S.map x ≫ (S.descent m').r ≅ (S.descent m).r ≫ F.map x,
      SquareComm (pasteNat (S.sq x).symm n) (P.trans.naturality x) (S.descent m).ψ.hom
        (S.descent m').ψ.hom :=
  (S.descent m).exists_rightSquare (S.descent m') (isMonadSquare_monadNat P μ η x) (S.linear_sq x)

/-- The square of the forgetful 1-morphisms at a 1-morphism. -/
def rightNat {m m' : M} (x : m ⟶ m') :
    S.map x ≫ (S.descent m').r ≅ (S.descent m).r ≫ F.map x :=
  (S.exists_rightNat x).choose

/-- The two squares at a 1-morphism paste to that of the monad. -/
theorem squareComm_rightNat {m m' : M} (x : m ⟶ m') :
    SquareComm (pasteNat (S.sq x).symm (S.rightNat x)) (P.trans.naturality x)
      (S.descent m).ψ.hom (S.descent m').ψ.hom :=
  (S.exists_rightNat x).choose_spec

/-- The comparison of the forgetful 1-morphisms exists. -/
theorem exists_rightAct (c : C) (m : M) :
    ∃ w : S.χApp c m ≫ (S.descent (A.actObj c m)).r ≅
        B.actHom (𝟙 c) (S.descent m).r ≫ F.χApp c m,
      SquareComm (pasteNat (S.χSq c m).symm w) (P.comparison c m)
        (B.mergeMap c (S.descent m).ψ.hom) (S.descent (A.actObj c m)).ψ.hom :=
  (B.actDescent c (S.descent m)).exists_rightSquare (S.descent (A.actObj c m))
    (isMonadSquare_monadAct P μ η c m) (S.linear_χSq c m)

/-- The comparison of the forgetful 1-morphisms. -/
def rightAct (c : C) (m : M) :
    S.χApp c m ≫ (S.descent (A.actObj c m)).r ≅ B.actHom (𝟙 c) (S.descent m).r ≫ F.χApp c m :=
  (S.exists_rightAct c m).choose

/-- The two comparisons paste to that of the monad. -/
theorem squareComm_rightAct (c : C) (m : M) :
    SquareComm (pasteNat (S.χSq c m).symm (S.rightAct c m)) (P.comparison c m)
      (B.mergeMap c (S.descent m).ψ.hom) (S.descent (A.actObj c m)).ψ.hom :=
  (S.exists_rightAct c m).choose_spec

/-- The squares at a 1-morphism pasted along ends. -/
theorem legsComm_sq {m m' : M} (x : m ⟶ m') :
    LegsComm (sqVPaste (S.sq x) (S.rightNat x).symm) (monadNat P x) (S.descent m).ψ.hom
      (S.descent m').ψ.hom := by
  rw [show sqVPaste (S.sq x) (S.rightNat x).symm = (pasteNat (S.sq x).symm (S.rightNat x)).symm
    from congrArg Iso.symm (sqVPaste_symm (S.sq x) (S.rightNat x).symm)]
  exact LegsComm.of_squareComm (S.squareComm_rightNat x)

/-- The comparisons pasted along ends. -/
theorem legsComm_χSq (c : C) (m : M) :
    LegsComm (sqVPaste (S.χSq c m) (S.rightAct c m).symm) (monadAct P c m)
      (B.mergeMap c (S.descent m).ψ.hom) (S.descent (A.actObj c m)).ψ.hom := by
  rw [show sqVPaste (S.χSq c m) (S.rightAct c m).symm =
      (pasteNat (S.χSq c m).symm (S.rightAct c m)).symm
    from congrArg Iso.symm (sqVPaste_symm (S.χSq c m) (S.rightAct c m).symm)]
  exact LegsComm.of_squareComm (S.squareComm_rightAct c m)

/-- The forgetful 1-morphisms as a pseudonatural transformation. -/
def ofSplitTrans : S.splitModule.toPseudofunctor ⟶ F.toPseudofunctor where
  app m := (S.descent m).r
  naturality x := S.rightNat x
  naturality_naturality {m m' f g} φ := by
    refine LegsComm.cancel_left_pasteNat (fun h => (S.descent m).whiskerLeft_injective h)
      (LegsComm.of_squareComm (S.squareComm_map₂ φ)) ?_
    exact LegsComm.congr_ends (S.descent m).ψ.symm (S.descent m').ψ.symm
      (SquareComm.inv _ _ (S.squareComm_rightNat f)) (SquareComm.inv _ _ (S.squareComm_rightNat g))
      (P.trans.naturality_naturality φ)
  naturality_id m := by
    have hid : SquareComm (idNat (P.trans.app m)).symm
        (pasteNat (idNat (S.left m)).symm (idNat (S.descent m).r).symm)
        (S.descent m).ψ.inv (S.descent m).ψ.inv := by
      rw [pasteNat_idNat_symm]
      exact squareComm_idNat_symm _
    have h : LegsComm (S.rightNat (𝟙 m)) (idNat (S.descent m).r).symm (S.mapId m).hom
        (F.mapId m).hom :=
      LegsComm.cancel_left_pasteNat (fun h => (S.descent m).whiskerLeft_injective h)
        (LegsComm.of_squareComm (S.squareComm_mapId m))
        (LegsComm.congr_ends (S.descent m).ψ.symm (S.descent m).ψ.symm
          (SquareComm.inv _ _ (S.squareComm_rightNat (𝟙 m))) hid
          (LegsComm.of_squareComm (P.trans.naturality_symm_mapId m)))
    simp only [LegsComm, idNat, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv] at h
    exact h.symm
  naturality_comp {m m' m''} f g := by
    have e₁ : (pasteNat (S.sq f) (S.sq g)).symm = sqVPaste (S.sq f).symm (S.sq g).symm :=
      (congrArg Iso.symm (sqVPaste_symm (S.sq f).symm (S.sq g).symm)).symm
    have e₂ : (pasteNat (P.trans.naturality f).symm (P.trans.naturality g).symm).symm =
        sqVPaste (P.trans.naturality f) (P.trans.naturality g) :=
      (congrArg Iso.symm (sqVPaste_symm (P.trans.naturality f) (P.trans.naturality g))).symm
    have hm := (SquareComm.inv _ _ (S.squareComm_rightNat f)).sqVPaste
      (SquareComm.inv _ _ (S.squareComm_rightNat g))
    rw [← pasteNat_sqVPaste, ← e₂, ← e₁] at hm
    have h : LegsComm (S.rightNat (f ≫ g)) (sqVPaste (S.rightNat f) (S.rightNat g))
        (S.mapComp f g).hom (F.mapComp f g).hom :=
      LegsComm.cancel_left_pasteNat (fun h => (S.descent m).whiskerLeft_injective h)
        (LegsComm.of_squareComm (S.squareComm_mapComp f g))
        (LegsComm.congr_ends (S.descent m).ψ.symm (S.descent m'').ψ.symm
          (SquareComm.inv _ _ (S.squareComm_rightNat (f ≫ g))) hm
          (LegsComm.of_squareComm (P.trans.naturality_symm_mapComp f g)))
    simp only [LegsComm, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom] at h
    exact h.symm

/-- **The forgetful module transformation.** -/
def ofSplit : S.splitModule ⟶ F where
  trans := S.ofSplitTrans
  comparison c m := S.rightAct c m
  comparison_naturality {c c' m m'} f x := by
    refine (core_cube_iff _ _ _ _ _ _).2 ?_
    have hh : SquareComm
        (sqVPaste (pasteNat (B.actNat (idNat f).symm (S.sq x)) (S.χSq c' m'))
          (pasteNat (B.actNat (idNat f).symm (S.rightNat x).symm) (S.rightAct c' m').symm))
        (sqVPaste (pasteNat (S.χSq c m) (S.sq (A.actHom f x)))
          (pasteNat (S.rightAct c m).symm (S.rightNat (A.actHom f x)).symm))
        (F.χNat f x).hom (F.χNat f x).hom := by
      rw [← pasteNat_sqVPaste, ← pasteNat_sqVPaste]
      exact SquareComm.of_legs (S.descent _).ψ
        (sqPaste2_legs (B.legsComm_actNat_sqVPaste f (S.legsComm_sq x)) (S.legsComm_χSq c' m'))
        (sqPaste2_legs (S.legsComm_χSq c m) (S.legsComm_sq _)) (monadAct_χNat P f x)
    have h := SquareComm.cancel_sqVPaste
      (fun h => (B.actDescent c (S.descent m)).whiskerLeft_injective h)
      (S.squareComm_χNat f x) hh
    rw [← show (B.actNat (idNat f) (S.rightNat x)).symm =
      B.actNat (idNat f).symm (S.rightNat x).symm from B.actNat_symm _ _] at h
    exact h
  assoc_axiom a b m := by
    refine (core_assocPrism_iff _ _ _ _ _
      (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (S.rightAct b m))
      (B.assocIdNat a b (S.descent m).r)).2 ?_
    have hh : SquareComm
        (sqVPaste (pasteNat (S.χSq (MC.tensorObj a b) m) (S.sq (A.assocApp a b m)))
          (pasteNat (S.rightAct (MC.tensorObj a b) m).symm (S.rightNat (A.assocApp a b m)).symm))
        (sqVPaste (pasteNat (B.assocIdNat a b (S.left m))
            (pasteNat (B.actNat (idNat (𝟙 a)).symm (S.χSq b m)) (S.χSq a (A.actObj b m))))
          (pasteNat (B.assocIdNat a b (S.descent m).r)
            (pasteNat (B.actNat (idNat (𝟙 a)).symm (S.rightAct b m).symm)
              (S.rightAct a (A.actObj b m)).symm)))
        (F.ω a b m).hom (F.ω a b m).hom := by
      rw [← pasteNat_sqVPaste, ← pasteNat_sqVPaste, ← pasteNat_sqVPaste]
      exact SquareComm.of_legs (S.descent _).ψ
        (sqPaste2_legs (S.legsComm_χSq _ m) (S.legsComm_sq _))
        (sqPaste2_legs (B.legsComm_assocIdNat_sqVPaste a b (S.descent m).ψ.hom)
          (sqPaste2_legs (B.legsComm_actNat_sqVPaste (𝟙 a) (S.legsComm_χSq b m))
            (S.legsComm_χSq a (A.actObj b m))))
        (monadAct_ω P a b m)
    have h := SquareComm.cancel_sqVPaste
      (fun h => (B.actDescent (MC.tensorObj a b) (S.descent m)).whiskerLeft_injective h)
      (S.squareComm_ω a b m) hh
    rw [idNat_id_eq_refl, ← show (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (S.rightAct b m)).symm =
      B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)).symm (S.rightAct b m).symm from B.actNat_symm _ _] at h
    exact h
  unit_axiom m := by
    refine (core_unitPrism_iff _ _ _ _ _).2 ?_
    have hh : SquareComm (sqVPaste (B.unitNat (S.left m)) (B.unitNat (S.descent m).r))
        (sqVPaste (pasteNat (S.χSq MC.tensorUnit.unit m) (S.sq (A.unitApp m)))
          (pasteNat (S.rightAct MC.tensorUnit.unit m).symm (S.rightNat (A.unitApp m)).symm))
        (F.γ m).hom (F.γ m).hom := by
      rw [← pasteNat_sqVPaste]
      exact SquareComm.of_legs (S.descent _).ψ
        (B.legsComm_unitNat_sqVPaste (S.descent m).ψ.hom)
        (sqPaste2_legs (S.legsComm_χSq _ m) (S.legsComm_sq _)) (monadAct_γ P m)
    exact SquareComm.cancel_sqVPaste
      (fun h => (B.actDescent MC.tensorUnit.unit (S.descent m)).whiskerLeft_injective h)
      (S.squareComm_γ m) hh

/-- The modification identifying the composite with the monad. -/
def splitIsoTrans : S.toSplit.trans ≫ S.ofSplit.trans ≅ P.trans :=
  Pseudofunctor.StrongTrans.isoMk (fun m => (S.descent m).ψ) fun {m m'} x => by
    rw [naturality_comp_eq_pasteNat]
    exact S.squareComm_rightNat x

/-- **The free transformation followed by the forgetful one is the monad.** -/
def splitIso : S.toSplit ≫ S.ofSplit ≅ P :=
  isoMk S.splitIsoTrans fun c m => by
    have h₁ : SquareComm (S.toSplit.compComparison S.ofSplit c m)
        (pasteNat (S.χSq c m).symm (S.rightAct c m))
        (B.mergeRight c (S.left m) (S.descent m).r).inv
        (𝟙 (S.left (A.actObj c m) ≫ (S.descent (A.actObj c m)).r)) := by
      refine SquareComm.inv (B.mergeRight c (S.left m) (S.descent m).r) (Iso.refl _) ?_
      simp [SquareComm, Transformation.compComparison_hom, toSplit, ofSplit]
      exact Category.id_comp _
    have h := h₁.comp (S.squareComm_rightAct c m)
    have e : (B.mergeRight c (S.left m) (S.descent m).r).inv ≫
        B.mergeMap c (S.descent m).ψ.hom =
        B.act.map₂ (f := 𝟙 c ×ₘ (S.left m ≫ (S.descent m).r)) (g := 𝟙 c ×ₘ P.trans.app m)
          (𝟙 (𝟙 c) ×ₘ (S.descent m).ψ.hom) := by
      rw [B.mergeMap_eq, Iso.inv_hom_id_assoc]
    exact (congrArg₂ (SquareComm _ _) e (Category.id_comp _)).mp h

end HigherFusion.ModuleTwoFunctor.PointwiseSplitting
