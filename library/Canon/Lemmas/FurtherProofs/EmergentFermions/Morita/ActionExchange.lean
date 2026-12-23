/-
The exchange of the endofunctors of a module 2-category with the action.
-/
import Canon.Lemmas.Bicategory.OverTriangle
import Canon.Lemmas.Bicategory.PentagonSquares
import Canon.Lemmas.Bicategory.PointwiseEquivalence
import Canon.Lemmas.Bicategory.UnitSquares
import Canon.Lemmas.TopologicalTheories.Fusion.CentreCellClosure
import Canon.Lemmas.HigherFusion.FusionTwo.Module.EvaluationUnit
import Canon.Lemmas.HigherFusion.FusionTwo.Module.WhiskerModifications
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.NaturalSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionSplit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.EvaluationAction

/-!
# The exchange of the endofunctors with the action

An endofunctor `F` of a module 2-category `M` comes with 1-morphisms `c ▷ F m ⟶ F (c ▷ m)`. They are
natural in the object `c`, in `m` and in `F`, and so form a transformation in three variables.

* `FurtherProofs.EmergentFermions.passActNat`: the naturality in all three variables.
* `FurtherProofs.EmergentFermions.passTrans`: the transformation.
* `FurtherProofs.EmergentFermions.isEquivalence_passTrans`: it is an equivalence.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open HigherFusion.LinearModuleEnd (cellApp)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Reorder

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {D : Type u₄} [Bicategory.{w₄, v₄} D]

/-- The unit constraint after moving the brackets of a product. -/
theorem reassoc_comp_mapId (G : A × B × C ⥤ᵖ D) (X : (A × B) × C) :
    (((Bicategory.Prod.reassoc A B C).toPseudofunctor.comp G).mapId X).hom =
      (G.mapId (X.1.1, X.1.2, X.2)).hom :=
  (congrArg (· ≫ (G.mapId (X.1.1, X.1.2, X.2)).hom) (G.map₂_id _)).trans (Category.id_comp _)

/-- The composition constraint after moving the brackets of a product. -/
theorem reassoc_comp_mapComp (G : A × B × C ⥤ᵖ D) {X Y Z : (A × B) × C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (((Bicategory.Prod.reassoc A B C).toPseudofunctor.comp G).mapComp f g).hom =
      (G.mapComp (f.1.1 ×ₘ f.1.2 ×ₘ f.2) (g.1.1 ×ₘ g.1.2 ×ₘ g.2)).hom :=
  (congrArg (· ≫ (G.mapComp (f.1.1 ×ₘ f.1.2 ×ₘ f.2) (g.1.1 ×ₘ g.1.2 ×ₘ g.2)).hom)
    (G.map₂_id _)).trans (Category.id_comp _)

/-- The unit constraint after exchanging the first two factors. -/
theorem swap_comp_mapId (G : (B × A) × C ⥤ᵖ D) (X : (A × B) × C) :
    ((((Bicategory.Prod.swap A B).toPseudofunctor.prod (Pseudofunctor.id C)).comp G).mapId X).hom =
      (G.mapId ((X.1.2, X.1.1), X.2)).hom :=
  (congrArg (· ≫ (G.mapId ((X.1.2, X.1.1), X.2)).hom) (G.map₂_id _)).trans (Category.id_comp _)

/-- The composition constraint after exchanging the first two factors. -/
theorem swap_comp_mapComp (G : (B × A) × C ⥤ᵖ D) {X Y Z : (A × B) × C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((((Bicategory.Prod.swap A B).toPseudofunctor.prod (Pseudofunctor.id C)).comp G).mapComp
      f g).hom = (G.mapComp ((f.1.2 ×ₘ f.1.1) ×ₘ f.2) ((g.1.2 ×ₘ g.1.1) ×ₘ g.2)).hom :=
  (congrArg (· ≫ (G.mapComp ((f.1.2 ×ₘ f.1.1) ×ₘ f.2) ((g.1.2 ×ₘ g.1.1) ×ₘ g.2)).hom)
    (G.map₂_id _)).trans (Category.id_comp _)

end Reorder

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {a b c p q r : Q}

/-- The first of two squares pasted along ends may be exchanged. -/
theorem legsComm_sqVPaste_left {o₀ o₁ o₂ q₀ q₁ q₂ : Q} {x : o₀ ⟶ q₀} {y : o₁ ⟶ q₁}
    {z : o₂ ⟶ q₂} {u u₂ : o₀ ⟶ o₁} {u' u₂' : q₀ ⟶ q₁} {v : o₁ ⟶ o₂} {v' : q₁ ⟶ q₂}
    {s : u ⟶ u₂} {t : u' ⟶ u₂'} {n : u ≫ y ≅ x ≫ u'} {n₂ : u₂ ≫ y ≅ x ≫ u₂'}
    (h : LegsComm n n₂ s t) (m : v ≫ z ≅ y ≫ v') :
    LegsComm (sqVPaste n m) (sqVPaste n₂ m) (s ▷ v) (t ▷ v') := by
  simpa using h.sqVPaste (LegsComm.refl m)

/-- The identity square at a 1-morphism, pasted with itself along ends. -/
theorem legsComm_unitSquare_sqVPaste (x : a ⟶ b) :
    LegsComm (sqVPaste (unitSquare x) (unitSquare x)) (unitSquare x) (λ_ (𝟙 a)).hom
      (λ_ (𝟙 b)).hom := by
  simp only [LegsComm, sqVPaste, unitSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- The comparison of a composite, read on the inverse squares. -/
theorem core_comparisonComp {o p q o' p' q' : Q} {x : o ⟶ o'} {x' : p ⟶ p'} {x'' : q ⟶ q'}
    {s : o ⟶ p} {t : p ⟶ q} {r : o ⟶ q} {s' : o' ⟶ p'} {t' : p' ⟶ q'}
    (σ : x ≫ s' ≅ s ≫ x') (τ : x' ≫ t' ≅ t ≫ x'') (e : s ≫ t ≅ r)
    {υ : x ≫ s' ≫ t' ⟶ r ≫ x''} (h : υ = (pasteNat σ τ).hom ≫ e.hom ▷ x'') :
    υ ≫ e.inv ▷ x'' = x ◁ 𝟙 (s' ≫ t') ≫ (sqVPaste σ.symm τ.symm).inv := by
  subst h
  simp [pasteNat, sqVPaste]

/-- The comparison of an identity, read on the inverse squares. -/
theorem core_comparisonId {x : a ⟶ b} {i : a ⟶ a} (e : i ≅ 𝟙 a) :
    (ρ_ x ≪≫ (λ_ x).symm ≪≫ whiskerRightIso e.symm x).hom ≫ e.hom ▷ x =
      x ◁ 𝟙 (𝟙 b) ≫ (unitSquare x).inv := by
  simp [unitSquare]

/-- Comparing composites after a change of the first 1-morphism. -/
theorem core_compareAfter {h h' : a ⟶ c} {y : a ⟶ b} {w : b ⟶ c} (i : h ⟶ h') (μ : h' ≅ y ≫ w)
    {z : b ⟶ p} {y' : p ⟶ q} {v : c ⟶ q} (e : w ≫ v ≅ z ≫ y') (z' : q ⟶ r) :
    (𝟙 (h ≫ v ≫ z') ≫ ((i ≫ μ.hom) ▷ (v ≫ z') ≫ (y ≫ w) ◁ 𝟙 (v ≫ z')) ≫ (α_ _ _ _).hom ≫
        y ◁ ((α_ w v z').inv ≫ e.hom ▷ z' ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) ≫ 𝟙 _ =
      (i ▷ (v ≫ z') ≫ h' ◁ 𝟙 (v ≫ z')) ≫ (whiskerRightIso μ (v ≫ z') ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso y ((α_ _ _ _).symm ≪≫ whiskerRightIso e z' ≪≫ α_ _ _ _) ≪≫
          (α_ _ _ _).symm).hom := by
  simp

/-- Comparing identities after a change of the first 1-morphism. -/
theorem core_compareId {y y' : a ⟶ a} (i : y ⟶ y') (j : y' ⟶ 𝟙 a) :
    𝟙 (y ≫ 𝟙 a) ≫ ((i ≫ j) ▷ 𝟙 a ≫ 𝟙 a ◁ 𝟙 (𝟙 a)) ≫ (λ_ (𝟙 a)).hom =
      (i ▷ 𝟙 a ≫ y' ◁ 𝟙 (𝟙 a)) ≫ (ρ_ y').hom ≫ j := by
  simp [unitors_equal]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  {F F' F'' : LinearModuleEnd k A} {c c' c'' : C} {m m' m'' : M}

/-- The exchange of endofunctors with the action, at 1-morphisms. -/
def passActNat (θ : F ⟶ F') (f : c ⟶ c') (x : m ⟶ m') :
    A.actHom f (F.1.map x ≫ θ.hom.trans.app m') ≫ F'.1.χApp c' m' ≅
      F.1.χApp c m ≫ F.1.map (A.actHom f x) ≫ θ.hom.trans.app (A.actObj c' m') :=
  whiskerRightIso (A.actHomIso (ρ_ f).symm (Iso.refl _) ≪≫
      (A.actComp f (𝟙 c') (F.1.map x) (θ.hom.trans.app m')).symm) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (θ.hom.comparison c' m').symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (F.1.χNat f x) _ ≪≫ α_ _ _ _

/-- The exchange is pasted from the naturality of `F` and the comparison of `θ`. -/
theorem legsComm_passActNat (θ : F ⟶ F') (f : c ⟶ c') (x : m ⟶ m') :
    LegsComm (passActNat θ f x) (sqVPaste (F.1.χNat f x) (θ.hom.comparison c' m').symm)
      (actSplit A f (F.1.map x) (θ.hom.trans.app m')).hom (𝟙 _) := by
  simp [LegsComm, passActNat, sqVPaste, actSplit]

/-- The comparisons are natural in 2-morphisms of endofunctors. -/
theorem legsComm_comparison {θ θ' : F ⟶ F'} (η : θ ⟶ θ') (c : C) (m : M) :
    LegsComm (θ.hom.comparison c m).symm (θ'.hom.comparison c m).symm
      (A.act.map₂ (𝟙 (𝟙 c) ×ₘ cellApp k A η m)) (cellApp k A η (A.actObj c m)) :=
  (legsComm_iff_inv _ _ _ _).2 (η.hom.2 c m).symm

/-- The exchange is compatible with 2-morphisms. -/
theorem passActNat_map₂ {θ θ' : F ⟶ F'} (η : θ ⟶ θ') {f f' : c ⟶ c'} (ζ : f ⟶ f')
    {x x' : m ⟶ m'} (ξ : x ⟶ x') : LegsComm (passActNat θ f x) (passActNat θ' f' x')
      (A.act.map₂ (ζ ×ₘ (F.1.map₂ ξ ▷ θ.hom.trans.app m' ≫ F.1.map x' ◁ cellApp k A η m')))
      (F.1.map₂ (A.act.map₂ (ζ ×ₘ ξ)) ▷ θ.hom.trans.app (A.actObj c' m') ≫
        F.1.map (A.actHom f' x') ◁ cellApp k A η (A.actObj c' m')) := by
  have hχ : LegsComm (F.1.χNat f x) (F.1.χNat f' x') (A.act.map₂ (ζ ×ₘ F.1.map₂ ξ))
      (F.1.map₂ (A.act.map₂ (ζ ×ₘ ξ))) := ModuleTwoFunctor.χNat_natural F.1 ζ ξ
  have h := ((legsComm_passActNat θ f x).comp (hχ.sqVPaste
    (legsComm_comparison η c' m'))).comp ((legsComm_passActNat θ' f' x').inv _ (Iso.refl _))
  refine h.of_eq ?_ ?_
  · rw [Iso.comp_inv_eq]
    exact (actSplit_natural A _ _ _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _)

/-- The naturality of `F` passes the comparison of `θ`. -/
theorem legsComm_exchange_comparison (θ : F ⟶ F') (f : c ⟶ c') (x : m ⟶ m') :
    LegsComm (sqVPaste (F.1.χNat f x) (θ.hom.comparison c' m').symm)
      (sqVPaste (θ.hom.comparison c m).symm (F'.1.χNat f x))
      (A.actNat (idNat f) (θ.hom.trans.naturality x)).hom
      (θ.hom.trans.naturality (A.actHom f x)).hom :=
  LegsComm.of_cube (θ.hom.comparison_naturality f x)

/-- The comparison of a composite is pasted from those of its factors. -/
theorem legsComm_comparison_comp (θ : F ⟶ F') (θ' : F' ⟶ F'') (c : C) (m : M) :
    LegsComm ((θ ≫ θ').hom.comparison c m).symm
      (sqVPaste (θ.hom.comparison c m).symm (θ'.hom.comparison c m).symm)
      (A.mergeRight c (θ.hom.trans.app m) (θ'.hom.trans.app m)).inv (𝟙 _) :=
  (legsComm_iff_inv _ _ _ _).2 (core_comparisonComp _ _ _
    (θ.hom.compComparison_hom θ'.hom c m))

/-- The naturality of `F` at composites. -/
theorem legsComm_χNat_comp (F : LinearModuleEnd k A) (f : c ⟶ c') (f' : c' ⟶ c'') (x : m ⟶ m')
    (x' : m' ⟶ m'') : LegsComm (F.1.χNat (f ≫ f') (x ≫ x'))
      (sqVPaste (F.1.χNat f x) (F.1.χNat f' x'))
      (A.act.map₂ (𝟙 (f ≫ f') ×ₘ (F.1.mapComp x x').hom) ≫
        (A.actComp f f' (F.1.map x) (F.1.map x')).inv)
      (F.1.map₂ (A.actComp f f' x x').inv ≫ (F.1.mapComp _ _).hom) :=
  LegsComm.inv (Pseudofunctor.mapComp _ (f ×ₘ x : (c, m) ⟶ (c', m')) (f' ×ₘ x')).symm
    (Pseudofunctor.mapComp _ _ _).symm
    (F.1.χ.naturality_sqVPaste (f ×ₘ x : (c, m) ⟶ (c', m')) (f' ×ₘ x'))

/-- The exchange at composites. -/
theorem passActNat_comp (θ : F ⟶ F') (θ' : F' ⟶ F'') (f : c ⟶ c') (f' : c' ⟶ c'') (x : m ⟶ m')
    (x' : m' ⟶ m'') : LegsComm (passActNat (θ ≫ θ') (f ≫ f') (x ≫ x'))
      (sqVPaste (passActNat θ f x) (passActNat θ' f' x'))
      (A.act.map₂ (𝟙 (f ≫ f') ×ₘ (evalComp k A (X := (F, _)) (Y := (F', _)) (Z := (F'', _))
          (θ ×ₘ x) (θ' ×ₘ x')).hom) ≫ (A.actComp f f' _ _).inv)
      ((F.1.map₂ (A.actComp f f' x x').inv ▷ _ ≫ _ ◁ 𝟙 _) ≫
        (evalComp k A (X := (F, _)) (Y := (F', _)) (Z := (F'', _)) (θ ×ₘ A.actHom f x)
          (θ' ×ₘ A.actHom f' x')).hom) := by
  have h := (legsComm_passActNat (θ ≫ θ') (f ≫ f') (x ≫ x')).comp
    (((legsComm_χNat_comp F f f' x x').sqVPaste (legsComm_comparison_comp θ θ' c'' m'')).comp
      ((legsComm_sqVPaste_assoc _ _ _).comp
        ((legsComm_sqVPaste_right _ ((LegsComm.inv (α_ _ _ _) (α_ _ _ _)
            (legsComm_sqVPaste_assoc _ _ _)).comp
          ((legsComm_sqVPaste_left (legsComm_exchange_comparison θ f' x') _).comp
            (legsComm_sqVPaste_assoc _ _ _)))).comp
          (LegsComm.inv (α_ _ _ _) (α_ _ _ _) (legsComm_sqVPaste_assoc _ _ _)))))
  have h' := LegsComm.inv (whiskerRightIso (actSplit A f (F.1.map x) (θ.hom.trans.app m')) _ ≪≫
    whiskerLeftIso _ (actSplit A f' (F'.1.map x') (θ'.hom.trans.app m''))) (Iso.refl _)
    (((legsComm_passActNat θ f x).sqVPaste (legsComm_passActNat θ' f' x')).of_eq rfl
      ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans
        ((Category.id_comp _).trans (whiskerLeft_id _ _))))
  refine (h.comp h').of_eq ?_ ?_
  · rw [Iso.comp_inv_eq]
    exact (actSplit_comp A f f' (F.1.mapComp x x') (θ.hom.trans.naturality x')
      (θ'.hom.trans.app m'')).symm
  · exact core_compareAfter (Q := M) _ (F.1.mapComp (A.actHom f x) (A.actHom f' x'))
      (θ.hom.trans.naturality (A.actHom f' x')) _

/-- The exchange at identities. -/
theorem passActNat_id (F : LinearModuleEnd k A) (c : C) (m : M) :
    LegsComm (passActNat (𝟙 F) (𝟙 c) (𝟙 m)) (unitSquare (F.1.χApp c m))
      (A.act.map₂ (𝟙 (𝟙 c) ×ₘ ((ρ_ (F.1.map (𝟙 m))).hom ≫ (F.1.mapId m).hom)) ≫
        (A.actIdIso c (F.1.obj m)).hom)
      ((F.1.map₂ (A.actIdIso c m).hom ▷ 𝟙 _ ≫ _ ◁ 𝟙 _) ≫ (ρ_ _).hom ≫
        (F.1.mapId (A.actObj c m)).hom) := by
  have h₁ : LegsComm (F.1.χNat (𝟙 c) (𝟙 m)) (unitSquare (F.1.χApp c m))
      (A.act.map₂ (𝟙 (𝟙 c) ×ₘ (F.1.mapId m).hom) ≫ (A.actIdIso c (F.1.obj m)).hom)
      (F.1.map₂ (A.actIdIso c m).hom ≫ (F.1.mapId (A.actObj c m)).hom) :=
    (ModuleTwoFunctor.χNat_id F.1 c m).symm
  have h₂ : LegsComm ((𝟙 F : F ⟶ F).hom.comparison c m).symm (unitSquare (F.1.χApp c m))
      (A.actIdIso c (F.1.obj m)).hom (𝟙 _) :=
    (legsComm_iff_inv _ _ _ _).2 (core_comparisonId (A.actIdIso c (F.1.obj m)))
  exact ((legsComm_passActNat (𝟙 F) (𝟙 c) (𝟙 m)).comp
    ((h₁.sqVPaste h₂).comp (legsComm_unitSquare_sqVPaste _))).of_eq
      (actSplit_id A c (F.1.mapId m).hom).symm (core_compareId (Q := M) _ _)

variable (k A)

/-- `((F, c), m) ↦ F (c ▷ m)`. -/
abbrev evalIter : (LinearModuleEnd k A × C) × M ⥤ᵖ M :=
  (Bicategory.Prod.reassoc (LinearModuleEnd k A) C M).toPseudofunctor.comp
    (((Pseudofunctor.id (LinearModuleEnd k A)).prod A.act).comp (evalAct k A))

/-- `((F, c), m) ↦ c ▷ F m`. -/
abbrev actIter : (LinearModuleEnd k A × C) × M ⥤ᵖ M :=
  ((Bicategory.Prod.swap (LinearModuleEnd k A) C).toPseudofunctor.prod (Pseudofunctor.id M)).comp
    ((Bicategory.Prod.reassoc C (LinearModuleEnd k A) M).toPseudofunctor.comp
      (((Pseudofunctor.id C).prod (evalAct k A)).comp A.act))

/-- The 1-morphisms `c ▷ F m ⟶ F (c ▷ m)` as a transformation in three variables. -/
def passTrans : actIter k A ⟶ evalIter k A where
  app X := X.1.1.1.χApp X.1.2 X.2
  naturality f := passActNat f.1.1 f.1.2 f.2
  naturality_naturality η := passActNat_map₂ η.1.1 η.1.2 η.2
  naturality_id X := by
    rw [reassoc_comp_mapId, swap_comp_mapId, reassoc_comp_mapId]
    exact (passActNat_id X.1.1 X.1.2 X.2).symm
  naturality_comp f g := by
    rw [reassoc_comp_mapComp, swap_comp_mapComp, reassoc_comp_mapComp]
    exact (passActNat_comp f.1.1 g.1.1 f.1.2 g.1.2 f.2 g.2).symm

theorem isEquivalence_passTrans : Bicategory.IsEquivalence (passTrans k A) :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun X => X.1.1.1.isEquivalence_χApp X.1.2 X.2

/-- The exchange as an adjoint equivalence. -/
def passEquivalence : Bicategory.Equivalence (actIter k A) (evalIter k A) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (isEquivalence_passTrans k A).choose_spec.1.some
    (isEquivalence_passTrans k A).choose_spec.2.some

end FurtherProofs.EmergentFermions

end
