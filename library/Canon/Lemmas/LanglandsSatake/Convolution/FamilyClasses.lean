import Canon.Lemmas.LanglandsSatake.Convolution.ClassCategoryFamilies

/-!
# The classes of families

A family of the right kind along the multiplication is a class of the pairing of lifted windows.
Natural, universal and associated families have natural, universal and associated classes.

## Main definitions

* `LanglandsSatake.AssociatorSystem.familyClass`

## Main results

* `LanglandsSatake.AssociatorSystem.comp_eq_of_gradedComp_eq`
* `LanglandsSatake.AssociatorSystem.pre_familyClass_eq`,
  `LanglandsSatake.AssociatorSystem.bijective_pre_familyClass`,
  `LanglandsSatake.AssociatorSystem.compL_familyClass_eq`
-/

noncomputable section

universe w v v' v'' u u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {Φ : PullbackSystem M} {E : ExternalSystem Φ} (N : AssociatorSystem E)

namespace AssociatorSystem

open PullbackSystem PullbackSystem.Classes

section Composites

variable {P Q R U V' W : V} {μPQ : (E.tensor.obj P).obj Q ⟶ U}
  {μUR : (E.tensor.obj U).obj R ⟶ W} {μQR : (E.tensor.obj Q).obj R ⟶ V'}
  {μPV : (E.tensor.obj P).obj V' ⟶ W}
  (hμ : N.assocV P Q R ≫ E.tmap (𝟙 P) μQR ≫ μPV = E.tmap μPQ (𝟙 R) ≫ μUR)
  {MP : M P} {MQ : M Q} {MR : M R} {MU : M U} {MV : M V'} {MW MW' : M W}
  {x : ∀ i, Ext ((Φ.pull μPQ).obj MU) (((E.ext P Q).obj MP).obj MQ) i} (hx : IsEven x)
  {y : ∀ i, Ext ((Φ.pull μUR).obj MW) (((E.ext U R).obj MU).obj MR) i} (hy : IsEven y)
  {x' : ∀ i, Ext ((Φ.pull μQR).obj MV) (((E.ext Q R).obj MQ).obj MR) i} (hx' : IsEven x')
  {y' : ∀ i, Ext ((Φ.pull μPV).obj MW') (((E.ext P V').obj MP).obj MV) i} (hy' : IsEven y')
  (α : MW ⟶ MW')

/-- **Equal products of families give equal composites of classes.** -/
theorem comp_eq_of_gradedComp_eq
    (h : gradedComp (gradedPre ((Φ.compMap (E.tmap μPQ (𝟙 R)) μUR _ rfl).app MW)
        (gradedPost (gradedMap (Φ.pull (E.tmap μPQ (𝟙 R))) y) ((E.thetaLeft μPQ MR).app MU)))
        (gradedMap ((E.ext _ R).flip.obj MR) x) =
      gradedPre ((Φ.pull (E.tmap μPQ (𝟙 R) ≫ μUR)).map α ≫
          (Φ.compMap (N.assocV P Q R) (E.tmap (𝟙 P) μQR ≫ μPV) _ hμ).app MW')
        (gradedPost (gradedMap (Φ.pull (N.assocV P Q R))
          (gradedComp (gradedPre ((Φ.compMap (E.tmap (𝟙 P) μQR) μPV _ rfl).app MW')
            (gradedPost (gradedMap (Φ.pull (E.tmap (𝟙 P) μQR)) y')
              ((E.thetaRight μQR MP).app MV))) (gradedMap ((E.ext P _).obj MP) x')))
          (N.assocM MP MQ MR))) :
    (classHom μUR y hy : (⟨W, MW⟩ : Φ.Classes) ⟶ ⟨_, _⟩) ≫
        E.prodHom (classHom μPQ x hx : (⟨U, MU⟩ : Φ.Classes) ⟶ ⟨_, _⟩)
          (𝟙 (⟨R, MR⟩ : Φ.Classes)) =
      (Φ.moduleMap W).map α ≫ (classHom μPV y' hy' : (⟨W, MW'⟩ : Φ.Classes) ⟶ ⟨_, _⟩) ≫
        E.prodHom (𝟙 (⟨P, MP⟩ : Φ.Classes))
          (classHom μQR x' hx' : (⟨V', MV⟩ : Φ.Classes) ⟶ ⟨_, _⟩) ≫
            N.assoc ⟨P, MP⟩ ⟨Q, MQ⟩ ⟨R, MR⟩ := by
  refine Eq.trans ?_ (congrArg (fun z => (Φ.moduleMap W).map α ≫ z) (Category.assoc _ _ _))
  set q := (classHom μPV y' hy' : (⟨W, MW'⟩ : Φ.Classes) ⟶ ⟨_, _⟩) ≫
    E.prodHom (𝟙 (⟨P, MP⟩ : Φ.Classes))
      (classHom μQR x' hx' : (⟨V', MV⟩ : Φ.Classes) ⟶ ⟨_, _⟩)
  have hl : Hom.cls ((classHom μUR y hy : (⟨W, MW⟩ : Φ.Classes) ⟶ ⟨_, _⟩) ≫
      E.prodHom (classHom μPQ x hx : (⟨U, MU⟩ : Φ.Classes) ⟶ ⟨_, _⟩)
        (𝟙 (⟨R, MR⟩ : Φ.Classes))) =
      gradedComp (gradedPre ((Φ.compMap (E.tmap μPQ (𝟙 R)) μUR _ rfl).app MW)
        (gradedPost (gradedMap (Φ.pull (E.tmap μPQ (𝟙 R))) y) ((E.thetaLeft μPQ MR).app MU)))
        (gradedMap ((E.ext _ R).flip.obj MR) x) := by
    refine Eq.trans (b := gradedComp (gradedPre ((Φ.compMap (E.tmap μPQ (𝟙 R)) μUR _ rfl).app MW)
      (gradedMap (Φ.pull (E.tmap μPQ (𝟙 R))) y)) (Hom.cls (E.prodHom
        (classHom μPQ x hx : (⟨U, MU⟩ : Φ.Classes) ⟶ ⟨_, _⟩) (𝟙 (⟨R, MR⟩ : Φ.Classes))))) rfl ?_
    rw [E.cls_prodHom_id_right μPQ hx MR]
    exact (gradedPost_gradedComp _ _ _).symm.trans
      (congrArg (gradedComp · _) (gradedPre_gradedPost _ _ _))
  have hr : Hom.cls q =
      gradedComp (gradedPre ((Φ.compMap (E.tmap (𝟙 P) μQR) μPV _ rfl).app MW')
        (gradedPost (gradedMap (Φ.pull (E.tmap (𝟙 P) μQR)) y')
          ((E.thetaRight μQR MP).app MV))) (gradedMap ((E.ext P _).obj MP) x') := by
    refine Eq.trans (b := gradedComp (gradedPre ((Φ.compMap (E.tmap (𝟙 P) μQR) μPV _ rfl).app MW')
      (gradedMap (Φ.pull (E.tmap (𝟙 P) μQR)) y')) (Hom.cls (E.prodHom (𝟙 (⟨P, MP⟩ : Φ.Classes))
        (classHom μQR x' hx' : (⟨V', MV⟩ : Φ.Classes) ⟶ ⟨_, _⟩)))) rfl ?_
    rw [E.cls_prodHom_id_left μQR hx' MP]
    exact (gradedPost_gradedComp _ _ _).symm.trans
      (congrArg (gradedComp · _) (gradedPre_gradedPost _ _ _))
  rw [← hl, ← hr] at h
  have e : q ≫ N.assoc ⟨P, MP⟩ ⟨Q, MQ⟩ ⟨R, MR⟩ =
      classHom (E.tmap μPQ (𝟙 R) ≫ μUR)
        (gradedPre ((Φ.compMap (N.assocV P Q R) (E.tmap (𝟙 P) μQR ≫ μPV) _ hμ).app MW')
          (gradedPost (gradedMap (Φ.pull (N.assocV P Q R)) (Hom.cls q)) (N.assocM MP MQ MR)))
        (((Hom.even q).gradedMap _).gradedPost _ |>.gradedPre _) := by
    refine Hom.ext' hμ ?_
    change gradedComp (gradedPre _ (gradedMap _ (Hom.cls q))) (gradedOf _) = gradedPre _ _
    refine (gradedComp_gradedOf _ _).trans ((gradedPre_gradedPost _ _ _).trans ?_)
    refine Eq.trans ?_ (gradedPre_gradedPre _ _ _).symm
    exact congrArg (gradedPre · _) (Φ.compMap_congr _ _ rfl hμ MW')
  refine Eq.trans ?_ ((congrArg (fun z => (Φ.moduleMap W).map α ≫ z) e).trans
    (moduleMap_comp_classHom _ _ _)).symm
  refine Hom.ext' rfl (h.trans ?_)
  rw [← gradedPre_gradedPre]
  exact (gradedPre_id _).symm

end Composites

variable {S : ℕ → ℕ → Type u''} [∀ a b, Category.{v''} (S a b)] (O : ℕ → ℕ → V)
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
  {a b c d : ℕ}

/-- The class of a family. -/
def familyClass {Z : S a c} {X : S b c} {Y : S a b}
    {x : ∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
      (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n}
    (hx : IsEven x) (hK : x ∈ K Z X Y) :
    (N.classCategory O L μ K hpent hpre hpost).pairing.Two Z X Y :=
  ⟨classHom (μ a b c) x hx, x, hx, hK, rfl⟩

section Two

variable {Z Z' : S a c} {X X' : S b c} {Y Y' : S a b}

/-- A class is known by its family. -/
theorem classFamily_injective {p q : (N.classCategory O L μ K hpent hpre hpost).pairing.Two Z X Y}
    (h : N.classFamily O L μ K hpent hpre hpost p = N.classFamily O L μ K hpent hpre hpost q) :
    p = q :=
  Subtype.ext ((N.classHom_classFamily O L μ K hpent hpre hpost p).trans
    (Eq.trans (by congr 1) (N.classHom_classFamily O L μ K hpent hpre hpost q).symm))

variable {x : ∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
    (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n} (hx : IsEven x) (hK : x ∈ K Z X Y)
  {x' : ∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z'))
    (((E.ext _ _).obj ((L b c).obj X')).obj ((L a b).obj Y')) n} (hx' : IsEven x')
  (hK' : x' ∈ K Z' X' Y')

/-- The family of the class of a family. -/
theorem classFamily_familyClass : N.classFamily O L μ K hpent hpre hpost
    (N.familyClass O L μ K hpent hpre hpost hx hK) = x :=
  classHom_inj (N.classHom_classFamily O L μ K hpent hpre hpost
    (N.familyClass O L μ K hpent hpre hpost hx hK)).symm

/-- **Natural families have natural classes.** -/
theorem pre_familyClass_eq {t : Z ⟶ Z'} {s : X ⟶ X'} {r : Y ⟶ Y'}
    (h : gradedPre ((Φ.pull (μ a b c)).map ((L a c).map t)) x' =
      gradedPost x (E.emap ((L b c).map s) ((L a b).map r))) :
    (N.classCategory O L μ K hpent hpre hpost).pairing.pre t
        (N.familyClass O L μ K hpent hpre hpost hx' hK') =
      (N.classCategory O L μ K hpent hpre hpost).pairing.postR r
        ((N.classCategory O L μ K hpent hpre hpost).pairing.postL s
          (N.familyClass O L μ K hpent hpre hpost hx hK)) := by
  refine N.classFamily_injective O L μ K hpent hpre hpost ?_
  rw [N.classFamily_pre O L μ K hpent hpre hpost,
    N.classFamily_postR_postL O L μ K hpent hpre hpost,
    N.classFamily_familyClass O L μ K hpent hpre hpost,
    N.classFamily_familyClass O L μ K hpent hpre hpost]
  exact h

/-- **A universal family has a universal class.** -/
theorem bijective_pre_familyClass {T : S a c} (heven : ∀ x ∈ K T X Y, IsEven x)
    (h : Set.BijOn (fun f : T ⟶ Z => gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f)) x) Set.univ
      (K T X Y)) :
    Function.Bijective fun f : T ⟶ Z => (N.classCategory O L μ K hpent hpre hpost).pairing.pre f
      (N.familyClass O L μ K hpent hpre hpost hx hK) :=
  (N.bijective_pre_iff_bijOn O L μ K hpent hpre hpost hx hK T heven).2 h

end Two

/-- **Associated families have associated classes.** -/
theorem compL_familyClass_eq {Z Z' : S a d} {U : S b d} {U' : S a c} {A : S c d} {B : S b c}
    {D : S a b} (hμ : N.assocV (O c d) (O b c) (O a b) ≫ E.tmap (𝟙 (O c d)) (μ a b c) ≫ μ a c d =
      E.tmap (μ b c d) (𝟙 (O a b)) ≫ μ a b d)
    {y : ∀ n, Ext ((Φ.pull (μ a b d)).obj ((L a d).obj Z))
      (((E.ext _ _).obj ((L b d).obj U)).obj ((L a b).obj D)) n} (hy : IsEven y) (kY : y ∈ K Z U D)
    {x : ∀ n, Ext ((Φ.pull (μ b c d)).obj ((L b d).obj U))
      (((E.ext _ _).obj ((L c d).obj A)).obj ((L b c).obj B)) n} (hx : IsEven x) (kX : x ∈ K U A B)
    {y' : ∀ n, Ext ((Φ.pull (μ a c d)).obj ((L a d).obj Z'))
      (((E.ext _ _).obj ((L c d).obj A)).obj ((L a c).obj U')) n} (hy' : IsEven y')
    (kY' : y' ∈ K Z' A U')
    {x' : ∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj U'))
      (((E.ext _ _).obj ((L b c).obj B)).obj ((L a b).obj D)) n} (hx' : IsEven x')
    (kX' : x' ∈ K U' B D) (f : Z ⟶ Z')
    (h : gradedComp (gradedPre ((Φ.compMap (E.tmap (μ b c d) (𝟙 (O a b))) (μ a b d) _ rfl).app _)
        (gradedPost (gradedMap (Φ.pull (E.tmap (μ b c d) (𝟙 (O a b)))) y)
          ((E.thetaLeft (μ b c d) ((L a b).obj D)).app ((L b d).obj U))))
        (gradedMap ((E.ext _ (O a b)).flip.obj ((L a b).obj D)) x) =
      gradedPre ((Φ.pull (E.tmap (μ b c d) (𝟙 (O a b)) ≫ μ a b d)).map ((L a d).map f) ≫
          (Φ.compMap (N.assocV (O c d) (O b c) (O a b))
            (E.tmap (𝟙 (O c d)) (μ a b c) ≫ μ a c d) _ hμ).app _)
        (gradedPost (gradedMap (Φ.pull (N.assocV (O c d) (O b c) (O a b)))
          (gradedComp (gradedPre ((Φ.compMap (E.tmap (𝟙 (O c d)) (μ a b c)) (μ a c d) _ rfl).app _)
            (gradedPost (gradedMap (Φ.pull (E.tmap (𝟙 (O c d)) (μ a b c))) y')
              ((E.thetaRight (μ a b c) ((L c d).obj A)).app ((L a c).obj U'))))
            (gradedMap ((E.ext (O c d) _).obj ((L c d).obj A)) x')))
          (N.assocM ((L c d).obj A) ((L b c).obj B) ((L a b).obj D)))) :
    (N.classCategory O L μ K hpent hpre hpost).pairing.compL
        (N.familyClass O L μ K hpent hpre hpost hy kY)
        (N.familyClass O L μ K hpent hpre hpost hx kX) =
      (N.classCategory O L μ K hpent hpre hpost).pairing.pre₃ f
        ((N.classCategory O L μ K hpent hpre hpost).pairing.compR
          (N.familyClass O L μ K hpent hpre hpost hy' kY')
          (N.familyClass O L μ K hpent hpre hpost hx' kX')) :=
  N.comp_eq_of_gradedComp_eq hμ hx hy hx' hy' _ h

end AssociatorSystem

end LanglandsSatake

end
