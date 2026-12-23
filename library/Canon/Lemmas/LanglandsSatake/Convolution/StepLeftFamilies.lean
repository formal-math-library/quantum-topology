import Canon.Lemmas.LanglandsSatake.Convolution.LeftFamilies
import Canon.Lemmas.LanglandsSatake.Fibre.PairingClasses

/-!
# The families of the changes of the left window by one step

One step of the change of the left window is the step of the realisation after an automorphism of
the lift of the distinguished object, which does not depend on the object.  So when the steps come
from isomorphisms `s` out of the products with the lifts, the family of that change is the
universal family moved by the inverse of `s`, up to an isomorphism of the first factor, which a
class on that factor absorbs.

## Main results

* `LanglandsSatake.AssociatorSystem.gradedPre_classFamily_tensor_map`
* `LanglandsSatake.AssociatorSystem.exists_leftFamily_succ_eq`
* `LanglandsSatake.ExternalSystem.gradedComp_actClasses_gradedPost_emap`
-/

noncomputable section

universe w v v' v'' v₀ u u' u'' u₀

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {Φ : PullbackSystem M} {E : ExternalSystem Φ}

/-- An isomorphism of the first factor is absorbed by the class following it. -/
theorem ExternalSystem.gradedComp_actClasses_gradedPost_emap (E : ExternalSystem Φ) {pt : V}
    (O : M pt) {P Q W : V} (μ : (E.tensor.obj P).obj Q ⟶ W) (p : W ⟶ pt)
    (q : (E.tensor.obj P).obj Q ⟶ pt) (h : μ ≫ p = q) {Z : M W} {A A₁ A' : M P} {B : M Q}
    (φ : ∀ n, Ext.{w} ((Φ.pull μ).obj Z) (((E.ext P Q).obj A).obj B) n) (a : A ≅ A₁)
    (κ : ∀ n, Ext.{w} A A' n) (x : ∀ n, Ext.{w} ((Φ.pull p).obj O) Z n) :
    gradedComp (Φ.actClasses O μ p q h (gradedPost φ (E.emap a.hom (𝟙 B))) x)
        (E.extClasses (gradedPre a.inv κ) (gradedOf (𝟙 B))) =
      gradedComp (Φ.actClasses O μ p q h φ x) (E.extClasses κ (gradedOf (𝟙 B))) := by
  have hB : gradedOf (𝟙 B) = gradedPre (𝟙 B) (gradedOf (𝟙 B)) := (gradedPre_id _).symm
  change gradedComp (gradedComp (gradedPre ((Φ.compMap μ p q h).app O) (gradedMap (Φ.pull μ) x))
      (gradedPost φ (E.emap a.hom (𝟙 B)))) _ = gradedComp (gradedComp _ φ) _
  rw [gradedComp_gradedPost, gradedPost_gradedComp]
  refine congrArg (gradedComp _) ?_
  conv_lhs => rw [hB]
  rw [E.extClasses_gradedPre, gradedPre_gradedPre, ← E.emap_comp, Iso.hom_inv_id,
    Category.comp_id, E.emap_id_id, gradedPre_id]

namespace AssociatorSystem

open PullbackSystem PullbackSystem.Classes Window

variable (N : AssociatorSystem E)
  {S : ℕ → ℕ → Type u''} [∀ a b, Category.{v''} (S a b)] (O : ℕ → ℕ → V)
  (L : ∀ a b, S a b ⥤ M (O a b))
  (μ : ∀ a b c, (E.tensor.obj (O b c)).obj (O a b) ⟶ O a c)
  (K : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b),
    Set (∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
      (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n))
  (hpent : ∀ X Y Z T : Φ.Classes,
      E.prodHom (𝟙 X) (N.assoc Y Z T) ≫ N.assoc X (E.prodObj Y Z) T ≫
          E.prodHom (N.assoc X Y Z) (𝟙 T) =
        N.assoc X Y (E.prodObj Z T) ≫ N.assoc (E.prodObj X Y) Z T)
  (hpre : ∀ {a b c : ℕ} {Z' Z : S a c} {X : S b c} {Y : S a b} (f : Z' ⟶ Z) {x},
      x ∈ K Z X Y → gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f)) x ∈ K Z' X Y)
  (hpost : ∀ {a b c : ℕ} {Z : S a c} {X X' : S b c} {Y Y' : S a b} (f : X ⟶ X') (g : Y ⟶ Y')
      {x}, x ∈ K Z X Y → gradedPost x (E.emap ((L b c).map f) ((L a b).map g)) ∈ K Z X' Y')
  {U : (N.classCategory O L μ K hpent hpre hpost).pairing.Universal}

/-- **The universal families are natural in the second factor.** -/
theorem gradedPre_classFamily_tensor_map {a b c : ℕ} (X : S b c) {Y Y' : S a b} (g : Y ⟶ Y') :
    gradedPre ((Φ.pull (μ a b c)).map ((L a c).map (((U.product.tensor a b c).obj X).map g)))
        (N.classFamily O L μ K hpent hpre hpost (U.class' X Y')) =
      gradedPost (N.classFamily O L μ K hpent hpre hpost (U.class' X Y))
        (((E.ext _ _).obj ((L b c).obj X)).map ((L a b).map g)) := by
  have h := (N.classFamily_pre O L μ K hpent hpre hpost (U.class' X Y')
      (((U.product.tensor a b c).obj X).map g)).symm.trans
    ((congrArg (N.classFamily O L μ K hpent hpre hpost)
      ((U.pre_lift _).trans (congrArg
        ((N.classCategory O L μ K hpent hpre hpost).pairing.postR g)
        ((N.classCategory O L μ K hpent hpre hpost).pairing.postL_id (U.class' X Y)).symm))).trans
      (N.classFamily_postR_postL O L μ K hpent hpre hpost (U.class' X Y) (𝟙 X) g))
  refine h.trans (congrArg (gradedPost _) ?_)
  simp only [ExternalSystem.emap, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]

variable {C : Type u₀} [Category.{v₀} C] {R : Realisation U.product C}
  {L' : ∀ {a b : ℕ}, a ≤ b → (Below R.lev (b - a) ⥤ S a b)}
  (η : ∀ {a b : ℕ} (h : a ≤ b), R.L a b ≅ L' h)

/-- **The families of one step of the change of the left window**, for steps that come from
isomorphisms `s` out of the products with the lifts. -/
theorem exists_leftFamily_succ_eq {c : ℕ} (hc : 0 < c)
    (s : ∀ (A : C) (hA : R.lev A ≤ c - 0),
      ((U.product.tensor 0 c (c + 1)).obj (R.unit c (c + 1))).obj ((L' hc.le).obj ⟨A, hA⟩) ≅
        (L' (hc.trans c.lt_succ_self).le).obj ⟨A, Realisation.lev_le_of_lt c.lt_succ_self hA⟩)
    (hs : ∀ (A : C) (hA : R.lev A ≤ c - 0), (R.step c hc A hA).inv =
      ((η (hc.trans c.lt_succ_self).le).hom.app
          ⟨A, Realisation.lev_le_of_lt c.lt_succ_self hA⟩ ≫ (s A hA).inv) ≫
        ((U.product.tensor 0 c (c + 1)).obj (R.unit c (c + 1))).map
          ((η hc.le).inv.app ⟨A, hA⟩)) :
    ∃ a : (L c (c + 1)).obj (R.unit c (c + 1)) ≅
        (L c (c + 1)).obj ((L' c.le_succ).obj ⟨R.one, R.lev_one_le _⟩),
      ∀ (A : C) (hA : R.lev A ≤ c - 0),
        N.leftFamily O L μ K hpent hpre hpost η hc c.lt_succ_self hA =
          gradedPost (gradedPre ((Φ.pull (μ 0 c (c + 1))).map ((L 0 (c + 1)).map (s A hA).inv))
              (N.classFamily O L μ K hpent hpre hpost
                (U.class' (R.unit c (c + 1)) ((L' hc.le).obj ⟨A, hA⟩))))
            (E.emap a.hom (𝟙 _)) := by
  let j : R.unit c (c + 1) ≅ R.unit c (c + 1) :=
    R.preimageIso hc c.lt_succ_self (R.base c (c + 1) hc c.lt_succ_self R.one (R.lev_one_le _) ≪≫
      (R.step c hc R.one (R.lev_one_le _)).symm)
  refine ⟨(L c (c + 1)).mapIso (j.symm ≪≫ (η c.le_succ).app ⟨R.one, R.lev_one_le _⟩),
    fun A hA => ?_⟩
  have hstep : (R.left hc c.lt_succ_self A hA).inv =
      (R.step c hc A hA).inv ≫ U.mapL j.inv (R.obj 0 c A hA) := by
    rw [R.left_zero, R.leftZero_self]
    rfl
  have hmid : (η (hc.trans c.lt_succ_self).le).inv.app
        ⟨A, Realisation.lev_le_of_lt c.lt_succ_self hA⟩ ≫ (R.step c hc A hA).inv =
      (s A hA).inv ≫ ((U.product.tensor 0 c (c + 1)).obj (R.unit c (c + 1))).map
        ((η hc.le).inv.app ⟨A, hA⟩) :=
    (congrArg (fun f => _ ≫ f) (hs A hA)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (fun f => f ≫ _) (Iso.inv_hom_id_app_assoc _ _ _)))
  have hcl : Realisation.leftClass η hc c.lt_succ_self hA =
      (N.classCategory O L μ K hpent hpre hpost).pairing.postR ((η hc.le).hom.app ⟨A, hA⟩)
        ((N.classCategory O L μ K hpent hpre hpost).pairing.postL
          (j.inv ≫ (η c.le_succ).hom.app _)
          ((N.classCategory O L μ K hpent hpre hpost).pairing.pre
            ((s A hA).inv ≫ ((U.product.tensor 0 c (c + 1)).obj (R.unit c (c + 1))).map
              ((η hc.le).inv.app ⟨A, hA⟩))
            (U.class' (R.unit c (c + 1)) (R.obj 0 c A hA)))) := by
    refine congrArg ((N.classCategory O L μ K hpent hpre hpost).pairing.postR _) ?_
    refine Eq.trans (congrArg ((N.classCategory O L μ K hpent hpre hpost).pairing.postL _) ?_)
      ((N.classCategory O L μ K hpent hpre hpost).pairing.postL_comp _ _ _).symm
    refine Eq.trans ?_ ((N.classCategory O L μ K hpent hpre hpost).pairing.pre_postL _ _ _)
    refine Eq.trans (congrArg ((N.classCategory O L μ K hpent hpre hpost).pairing.pre _)
      ((congrArg (fun f => (N.classCategory O L μ K hpent hpre hpost).pairing.pre f _) hstep).trans
        (((N.classCategory O L μ K hpent hpre hpost).pairing.pre_comp _ _ _).trans
          (congrArg ((N.classCategory O L μ K hpent hpre hpost).pairing.pre _) (U.pre_lift _)))))
      (((N.classCategory O L μ K hpent hpre hpost).pairing.pre_comp _ _ _).symm.trans
        (congrArg (fun f => (N.classCategory O L μ K hpent hpre hpost).pairing.pre f _) hmid))
  have hnat := N.gradedPre_classFamily_tensor_map O L μ K hpent hpre hpost (U := U)
    (R.unit c (c + 1)) ((η hc.le).inv.app ⟨A, hA⟩)
  have hmap : (Φ.pull (μ 0 c (c + 1))).map ((L 0 (c + 1)).map
      ((s A hA).inv ≫ ((U.product.tensor 0 c (c + 1)).obj (R.unit c (c + 1))).map
        ((η hc.le).inv.app ⟨A, hA⟩))) =
      (Φ.pull (μ 0 c (c + 1))).map ((L 0 (c + 1)).map (s A hA).inv) ≫
        (Φ.pull (μ 0 c (c + 1))).map ((L 0 (c + 1)).map
          (((U.product.tensor 0 c (c + 1)).obj (R.unit c (c + 1))).map
            ((η hc.le).inv.app ⟨A, hA⟩))) :=
    (congrArg (Φ.pull (μ 0 c (c + 1))).map ((L 0 (c + 1)).map_comp _ _)).trans
      ((Φ.pull (μ 0 c (c + 1))).map_comp _ _)
  refine (congrArg (N.classFamily O L μ K hpent hpre hpost) hcl).trans
    ((N.classFamily_postR_postL O L μ K hpent hpre hpost _ _ _).trans ?_)
  refine (congrArg (gradedPost · _) ((N.classFamily_pre O L μ K hpent hpre hpost _ _).trans
    ((congrArg (fun f => gradedPre f _) hmap).trans ((gradedPre_gradedPre _ _ _).symm.trans
      ((congrArg (gradedPre _) hnat).trans (gradedPre_gradedPost _ _ _).symm))))).trans ?_
  refine (gradedPost_gradedPost _ _ _).trans (congrArg (gradedPost _) ?_)
  simp only [ExternalSystem.emap, Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom, Iso.app_hom,
    CategoryTheory.Functor.map_id, Category.comp_id, NatTrans.naturality_assoc,
    ← Functor.map_comp, Iso.inv_hom_id_app]

end AssociatorSystem

end LanglandsSatake

end
