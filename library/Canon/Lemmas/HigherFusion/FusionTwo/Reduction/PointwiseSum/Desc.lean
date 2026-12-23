/-
Module transformations out of a pointwise sum.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.RightTransformation
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSum.Inclusion

/-!
# Module transformations out of a pointwise sum

A family of module transformations out of the summands gives one out of the sum, with them as the
composites with the inclusions.

* `HigherFusion.ModuleTwoFunctor.PointwiseSum.desc`: the transformation.
* `HigherFusion.ModuleTwoFunctor.PointwiseSum.descIso`: its composites with the inclusions.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction.IsCover

variable {D : Type*} [Bicategory D] {J : Type*} {a a' : J → D} {c c' d d' : D}
  {l : ∀ j, a j ⟶ c} {l' : ∀ j, a' j ⟶ c'}

/-- **The square between 1-morphisms out of two covered objects.** -/
theorem exists_descSquare (hl : IsCover l) {v : c ⟶ c'} {r : c ⟶ d} {r' : c' ⟶ d'} {w : d ⟶ d'}
    {u : ∀ j, a j ⟶ a' j} {θ : ∀ j, a j ⟶ d} {θ' : ∀ j, a' j ⟶ d'}
    (σ : ∀ j, l j ≫ v ≅ u j ≫ l' j) (ψ : ∀ j, l j ≫ r ≅ θ j) (ψ' : ∀ j, l' j ≫ r' ≅ θ' j)
    (ν : ∀ j, u j ≫ θ' j ≅ θ j ≫ w) :
    ∃ n : v ≫ r' ≅ r ≫ w,
      ∀ j, SquareComm (pasteNat (σ j).symm n) (ν j) (ψ j).hom (ψ' j).hom := by
  obtain ⟨n, hn⟩ := hl.exists_whiskerLeftIso fun j =>
    (α_ (l j) v r').symm ≪≫ whiskerRightIso (σ j) r' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (u j) (ψ' j) ≪≫
      ν j ≪≫ whiskerRightIso (ψ j).symm w ≪≫ α_ _ _ _
  exact ⟨n, fun j => by simp [SquareComm, Bicategory.pasteNat, hn j]⟩

end HigherFusion.Reduction.IsCover

namespace HigherFusion.ModuleTwoFunctor.PointwiseSum

open Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {J : Type*}
  {F : J → ModuleTwoFunctor A B} (S : PointwiseSum F) {H : ModuleTwoFunctor A B}
  (θ : ∀ j, F j ⟶ H)

/-- The component of the descended transformation. -/
def descApp (m : M) : S.obj m ⟶ H.obj m :=
  ((S.cover m).exists_comp fun j => (θ j).trans.app m).choose

/-- The components restrict to the given ones. -/
def descAppIso (m : M) (j : J) : S.left m j ≫ S.descApp θ m ≅ (θ j).trans.app m :=
  (((S.cover m).exists_comp fun j => (θ j).trans.app m).choose_spec j).some

/-- The square of the descended components at a 1-morphism exists. -/
theorem exists_descNat {m m' : M} (x : m ⟶ m') :
    ∃ n : S.map x ≫ S.descApp θ m' ≅ S.descApp θ m ≫ H.map x,
      ∀ j, SquareComm (pasteNat (S.sq x j).symm n) ((θ j).trans.naturality x)
        (S.descAppIso θ m j).hom (S.descAppIso θ m' j).hom :=
  (S.cover m).exists_descSquare (S.sq x) (S.descAppIso θ m) (S.descAppIso θ m')
    fun j => (θ j).trans.naturality x

/-- The square of the descended components at a 1-morphism. -/
def descNat {m m' : M} (x : m ⟶ m') :
    S.map x ≫ S.descApp θ m' ≅ S.descApp θ m ≫ H.map x :=
  (S.exists_descNat θ x).choose

/-- The squares at a 1-morphism paste to the given ones. -/
theorem squareComm_descNat {m m' : M} (x : m ⟶ m') (j : J) :
    SquareComm (pasteNat (S.sq x j).symm (S.descNat θ x)) ((θ j).trans.naturality x)
      (S.descAppIso θ m j).hom (S.descAppIso θ m' j).hom :=
  (S.exists_descNat θ x).choose_spec j

/-- The comparison of the descended components exists. -/
theorem exists_descAct (c : C) (m : M) :
    ∃ w : S.χApp c m ≫ S.descApp θ (A.actObj c m) ≅
        B.actHom (𝟙 c) (S.descApp θ m) ≫ H.χApp c m,
      ∀ j, SquareComm (pasteNat (S.χSq c m j).symm w) ((θ j).comparison c m)
        (B.mergeMap c (S.descAppIso θ m j).hom) (S.descAppIso θ (A.actObj c m) j).hom := by
  obtain ⟨w, hw⟩ := (S.actCover c m).exists_descSquare (S.χSq c m)
    (fun j => B.mergeRight c _ _ ≪≫ B.actHomIso (Iso.refl _) (S.descAppIso θ m j))
    (S.descAppIso θ (A.actObj c m)) fun j => (θ j).comparison c m
  refine ⟨w, fun j => ?_⟩
  rw [B.mergeMap_eq]
  exact hw j

/-- The comparison of the descended components. -/
def descAct (c : C) (m : M) :
    S.χApp c m ≫ S.descApp θ (A.actObj c m) ≅ B.actHom (𝟙 c) (S.descApp θ m) ≫ H.χApp c m :=
  (S.exists_descAct θ c m).choose

/-- The comparisons paste to the given ones. -/
theorem squareComm_descAct (c : C) (m : M) (j : J) :
    SquareComm (pasteNat (S.χSq c m j).symm (S.descAct θ c m)) ((θ j).comparison c m)
      (B.mergeMap c (S.descAppIso θ m j).hom) (S.descAppIso θ (A.actObj c m) j).hom :=
  (S.exists_descAct θ c m).choose_spec j

/-- The squares at a 1-morphism pasted along ends. -/
theorem legsComm_sq {m m' : M} (x : m ⟶ m') (j : J) :
    LegsComm (sqVPaste (S.sq x j) (S.descNat θ x).symm) (monadNat (θ j) x)
      (S.descAppIso θ m j).hom (S.descAppIso θ m' j).hom := by
  rw [show sqVPaste (S.sq x j) (S.descNat θ x).symm =
      (pasteNat (S.sq x j).symm (S.descNat θ x)).symm
    from congrArg Iso.symm (sqVPaste_symm (S.sq x j) (S.descNat θ x).symm)]
  exact LegsComm.of_squareComm (S.squareComm_descNat θ x j)

/-- The comparisons pasted along ends. -/
theorem legsComm_χSq (c : C) (m : M) (j : J) :
    LegsComm (sqVPaste (S.χSq c m j) (S.descAct θ c m).symm) (monadAct (θ j) c m)
      (B.mergeMap c (S.descAppIso θ m j).hom) (S.descAppIso θ (A.actObj c m) j).hom := by
  rw [show sqVPaste (S.χSq c m j) (S.descAct θ c m).symm =
      (pasteNat (S.χSq c m j).symm (S.descAct θ c m)).symm
    from congrArg Iso.symm (sqVPaste_symm (S.χSq c m j) (S.descAct θ c m).symm)]
  exact LegsComm.of_squareComm (S.squareComm_descAct θ c m j)

/-- The descended components as a pseudonatural transformation. -/
def descTrans : S.sumModule.toPseudofunctor ⟶ H.toPseudofunctor where
  app m := S.descApp θ m
  naturality x := S.descNat θ x
  naturality_naturality {m m' f g} φ := (S.cover m).hom_ext fun j =>
    (LegsComm.of_squareComm (S.squareComm_map₂ φ j)).whiskerLeft_of_pasteNat
      (LegsComm.congr_ends (S.descAppIso θ m j).symm (S.descAppIso θ m' j).symm
        (SquareComm.inv _ _ (S.squareComm_descNat θ f j))
        (SquareComm.inv _ _ (S.squareComm_descNat θ g j))
        ((θ j).trans.naturality_naturality φ))
  naturality_id m := by
    have h : LegsComm (S.descNat θ (𝟙 m)) (idNat (S.descApp θ m)).symm (S.mapId m).hom
        (H.mapId m).hom := (S.cover m).hom_ext fun j => by
      refine (LegsComm.of_squareComm (S.squareComm_mapId m j)).whiskerLeft_of_pasteNat
        (LegsComm.congr_ends (S.descAppIso θ m j).symm (S.descAppIso θ m j).symm
          (SquareComm.inv _ _ (S.squareComm_descNat θ (𝟙 m) j)) ?_
          (LegsComm.of_squareComm ((θ j).trans.naturality_symm_mapId m)))
      rw [pasteNat_idNat_symm]
      exact squareComm_idNat_symm _
    simp only [LegsComm, idNat, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv] at h
    exact h.symm
  naturality_comp {m m' m''} f g := by
    have h : LegsComm (S.descNat θ (f ≫ g)) (sqVPaste (S.descNat θ f) (S.descNat θ g))
        (S.mapComp f g).hom (H.mapComp f g).hom := (S.cover m).hom_ext fun j => by
      have e₁ : (pasteNat (S.sq f j) (S.sq g j)).symm =
          sqVPaste (S.sq f j).symm (S.sq g j).symm :=
        (congrArg Iso.symm (sqVPaste_symm (S.sq f j).symm (S.sq g j).symm)).symm
      have e₂ : (pasteNat ((θ j).trans.naturality f).symm ((θ j).trans.naturality g).symm).symm =
          sqVPaste ((θ j).trans.naturality f) ((θ j).trans.naturality g) :=
        (congrArg Iso.symm (sqVPaste_symm ((θ j).trans.naturality f)
          ((θ j).trans.naturality g))).symm
      have hm := (SquareComm.inv _ _ (S.squareComm_descNat θ f j)).sqVPaste
        (SquareComm.inv _ _ (S.squareComm_descNat θ g j))
      rw [← pasteNat_sqVPaste, ← e₂, ← e₁] at hm
      exact (LegsComm.of_squareComm (S.squareComm_mapComp f g j)).whiskerLeft_of_pasteNat
        (LegsComm.congr_ends (S.descAppIso θ m j).symm (S.descAppIso θ m'' j).symm
          (SquareComm.inv _ _ (S.squareComm_descNat θ (f ≫ g) j)) hm
          (LegsComm.of_squareComm ((θ j).trans.naturality_symm_mapComp f g)))
    simp only [LegsComm, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom] at h
    exact h.symm

/-- **The descended module transformation.** -/
def desc : S.sumModule ⟶ H where
  trans := S.descTrans θ
  comparison c m := S.descAct θ c m
  comparison_naturality {c c' m m'} f x := by
    refine (core_cube_iff _ _ _ _ _ _).2 ?_
    have h : SquareComm
        (pasteNat (B.actNat (idNat f).symm (S.descNat θ x).symm) (S.descAct θ c' m').symm)
        (pasteNat (S.descAct θ c m).symm (S.descNat θ (A.actHom f x)).symm)
        (S.χNat f x).hom (H.χNat f x).hom := (S.actCover c m).hom_ext fun j => by
      refine SquareComm.whiskerLeft_of_sqVPaste (S.squareComm_χNat f x j) ?_
      rw [← pasteNat_sqVPaste, ← pasteNat_sqVPaste]
      exact SquareComm.of_legs (S.descAppIso θ _ j)
        (sqPaste2_legs (B.legsComm_actNat_sqVPaste f (S.legsComm_sq θ x j))
          (S.legsComm_χSq θ c' m' j))
        (sqPaste2_legs (S.legsComm_χSq θ c m j) (S.legsComm_sq θ _ j)) (monadAct_χNat (θ j) f x)
    rw [← show (B.actNat (idNat f) (S.descNat θ x)).symm =
      B.actNat (idNat f).symm (S.descNat θ x).symm from B.actNat_symm _ _] at h
    exact h
  assoc_axiom a b m := by
    refine (core_assocPrism_iff _ _ _ _ _
      (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (S.descAct θ b m))
      (B.assocIdNat a b (S.descApp θ m))).2 ?_
    have h : SquareComm
        (pasteNat (S.descAct θ (MC.tensorObj a b) m).symm (S.descNat θ (A.assocApp a b m)).symm)
        (pasteNat (B.assocIdNat a b (S.descApp θ m))
          (pasteNat (B.actNat (idNat (𝟙 a)).symm (S.descAct θ b m).symm)
            (S.descAct θ a (A.actObj b m)).symm))
        (S.ω a b m).hom (H.ω a b m).hom := (S.actCover (MC.tensorObj a b) m).hom_ext fun j => by
      refine SquareComm.whiskerLeft_of_sqVPaste (S.squareComm_ω a b m j) ?_
      rw [← pasteNat_sqVPaste, ← pasteNat_sqVPaste, ← pasteNat_sqVPaste]
      exact SquareComm.of_legs (S.descAppIso θ _ j)
        (sqPaste2_legs (S.legsComm_χSq θ _ m j) (S.legsComm_sq θ _ j))
        (sqPaste2_legs (B.legsComm_assocIdNat_sqVPaste a b (S.descAppIso θ m j).hom)
          (sqPaste2_legs (B.legsComm_actNat_sqVPaste (𝟙 a) (S.legsComm_χSq θ b m j))
            (S.legsComm_χSq θ a (A.actObj b m) j)))
        (monadAct_ω (θ j) a b m)
    rw [idNat_id_eq_refl, ← show (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (S.descAct θ b m)).symm =
      B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)).symm (S.descAct θ b m).symm from B.actNat_symm _ _] at h
    exact h
  unit_axiom m := by
    refine (core_unitPrism_iff _ _ _ _ _).2 ?_
    have h : SquareComm (B.unitNat (S.descApp θ m))
        (pasteNat (S.descAct θ MC.tensorUnit.unit m).symm (S.descNat θ (A.unitApp m)).symm)
        (S.γ m).hom (H.γ m).hom := (S.actCover MC.tensorUnit.unit m).hom_ext fun j => by
      refine SquareComm.whiskerLeft_of_sqVPaste (S.squareComm_γ m j) ?_
      rw [← pasteNat_sqVPaste]
      exact SquareComm.of_legs (S.descAppIso θ _ j)
        (B.legsComm_unitNat_sqVPaste (S.descAppIso θ m j).hom)
        (sqPaste2_legs (S.legsComm_χSq θ _ m j) (S.legsComm_sq θ _ j)) (monadAct_γ (θ j) m)
    exact h

/-- The modification identifying the composite with an inclusion. -/
def descIsoTrans (j : J) : (S.inclusion j).trans ≫ (S.desc θ).trans ≅ (θ j).trans :=
  Pseudofunctor.StrongTrans.isoMk (fun m => S.descAppIso θ m j) fun {m m'} x => by
    rw [naturality_comp_eq_pasteNat]
    exact S.squareComm_descNat θ x j

/-- **The composites with the inclusions are the given transformations.** -/
def descIso (j : J) : S.inclusion j ≫ S.desc θ ≅ θ j :=
  isoMk (S.descIsoTrans θ j) fun c m => by
    have h₁ : SquareComm ((S.inclusion j).compComparison (S.desc θ) c m)
        (pasteNat (S.χSq c m j).symm (S.descAct θ c m))
        (B.mergeRight c (S.left m j) (S.descApp θ m)).inv
        (𝟙 (S.left (A.actObj c m) j ≫ S.descApp θ (A.actObj c m))) := by
      refine SquareComm.inv (B.mergeRight c (S.left m j) (S.descApp θ m)) (Iso.refl _) ?_
      simp [SquareComm, Transformation.compComparison_hom, inclusion, desc]
      exact Category.id_comp _
    have h := h₁.comp (S.squareComm_descAct θ c m j)
    have e : (B.mergeRight c (S.left m j) (S.descApp θ m)).inv ≫
        B.mergeMap c (S.descAppIso θ m j).hom =
        B.act.map₂ (f := 𝟙 c ×ₘ (S.left m j ≫ S.descApp θ m)) (g := 𝟙 c ×ₘ (θ j).trans.app m)
          (𝟙 (𝟙 c) ×ₘ (S.descAppIso θ m j).hom) := by
      rw [B.mergeMap_eq, Iso.inv_hom_id_assoc]
    exact (congrArg₂ (SquareComm _ _) e (Category.id_comp _)).mp h

end HigherFusion.ModuleTwoFunctor.PointwiseSum
