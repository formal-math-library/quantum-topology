import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesAssociator
import Canon.Lemmas.LanglandsSatake.Window.ClassPairing

/-!
# Pairings of windows by graded classes

Windows lifted to modules on spaces with multiplications `μ` have as pairing the even families of
classes `μ^* L Z → L X ⊠ L Y` of given kinds, with the composites of graded classes.

## Main definitions

* `LanglandsSatake.PullbackSystem.moduleMap`: the modules on a space inside the graded classes.
* `LanglandsSatake.AssociatorSystem.classCategory`: the pairing data of lifted windows.
-/

noncomputable section

universe w v v' v'' u u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]

open PullbackSystem PullbackSystem.Classes

namespace PullbackSystem

variable (Φ : PullbackSystem M)

omit [∀ P, EnoughInjectives (M P)] in
theorem cls_moduleMap_comp (P : V) {A B C : M P} (a : A ⟶ B) (b : B ⟶ C) :
    gradedOf ((Φ.idMap P).app A ≫ a ≫ b) =
      gradedPre (eqToHom (by rw [Category.id_comp]))
        (gradedComp (gradedPre ((Φ.compMap (𝟙 P) (𝟙 P) _ rfl).app A)
          (gradedMap (Φ.pull (𝟙 P)) (gradedOf ((Φ.idMap P).app A ≫ a))))
          (gradedOf ((Φ.idMap P).app B ≫ b))) := by
  rw [gradedMap_gradedOf, gradedPre_gradedOf, gradedOf_gradedComp, gradedPre_gradedOf,
    gradedPre_gradedOf]
  refine congrArg gradedOf ?_
  simp only [Functor.map_comp, Category.assoc, Functor.id_obj, Functor.comp_obj]
  rw [reassoc_of% Φ.idMap_right (𝟙 P) rfl A]
  erw [(Φ.idMap P).naturality_assoc a]
  simp

/-- The modules on a space, as objects with maps of degree zero over the identity. -/
def moduleMap (P : V) : M P ⥤ Φ.Classes where
  obj A := ⟨P, A⟩
  map a :=
    { base := 𝟙 P
      cls := gradedOf ((Φ.idMap P).app _ ≫ a)
      even := isEven_gradedOf _ }
  map_id A := Hom.ext' rfl <| by
    change gradedOf ((Φ.idMap P).app A ≫ 𝟙 A) =
      gradedPre (eqToHom _) (gradedOf ((Φ.idMap P).app A))
    erw [Category.comp_id]
    exact (gradedPre_id _).symm
  map_comp a b := Hom.ext' (Category.id_comp _).symm (Φ.cls_moduleMap_comp P a b)

variable {Φ} {P W : V} (μ : P ⟶ W) {Z Z' : M W} {K K' : M P}

omit [∀ P, EnoughInjectives (M P)] in
theorem cls_pre_moduleMap (f : Z' ⟶ Z) (x : ∀ n, Ext ((Φ.pull μ).obj Z) K n) :
    gradedComp (gradedPre ((Φ.compMap μ (𝟙 W) _ rfl).app Z')
        (gradedMap (Φ.pull μ) (gradedOf ((Φ.idMap W).app Z' ≫ f)))) x =
      gradedPre (eqToHom (by rw [Category.comp_id])) (gradedPre ((Φ.pull μ).map f) x) := by
  rw [gradedMap_gradedOf, gradedPre_gradedOf, gradedOf_gradedComp, Functor.map_comp,
    gradedPre_gradedPre]
  refine congrArg (gradedPre · x) ?_
  rw [← Category.assoc, Φ.idMap_right μ rfl Z']

theorem cls_post_moduleMap (x : ∀ n, Ext ((Φ.pull μ).obj Z) K n) (g : K ⟶ K') :
    gradedComp (gradedPre ((Φ.compMap (𝟙 P) μ _ rfl).app Z) (gradedMap (Φ.pull (𝟙 P)) x))
        (gradedOf ((Φ.idMap P).app K ≫ g)) =
      gradedPre (eqToHom (by rw [Category.id_comp])) (gradedPost x g) := by
  rw [gradedComp_gradedOf, gradedPre_gradedPost, ← gradedPost_gradedPost,
    gradedMap_naturality (Φ.idMap P) x, gradedMap_id, gradedPre_gradedPost, gradedPre_gradedPre]
  exact congrArg (gradedPre · (gradedPost x g)) (Φ.idMap_left μ rfl Z)

/-- An even family of classes along a map, as a map of graded classes. -/
@[simps]
def classHom (x : ∀ n, Ext ((Φ.pull μ).obj Z) K n) (hx : IsEven x) :
    (⟨W, Z⟩ : Φ.Classes) ⟶ ⟨P, K⟩ where
  base := μ
  cls := x
  even := hx

theorem moduleMap_comp_classHom (f : Z' ⟶ Z) {x : ∀ n, Ext ((Φ.pull μ).obj Z) K n}
    (hx : IsEven x) :
    (Φ.moduleMap W).map f ≫ classHom μ x hx =
      classHom μ (gradedPre ((Φ.pull μ).map f) x) (hx.gradedPre _) :=
  Hom.ext' (Category.comp_id μ) (cls_pre_moduleMap μ f x)

theorem classHom_comp_moduleMap {x : ∀ n, Ext ((Φ.pull μ).obj Z) K n} (hx : IsEven x)
    (g : K ⟶ K') :
    classHom μ x hx ≫ (Φ.moduleMap P).map g = classHom μ (gradedPost x g) (hx.gradedPost g) :=
  Hom.ext' (Category.id_comp μ) (cls_post_moduleMap μ x g)

end PullbackSystem

namespace ExternalSystem

variable {Φ : PullbackSystem M} (E : ExternalSystem Φ) {P Q : V} {A A' : M P} {B B' : M Q}

omit [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)] in
theorem emap_comp {A'' : M P} {B'' : M Q} (a : A ⟶ A') (a' : A' ⟶ A'') (b : B ⟶ B')
    (b' : B' ⟶ B'') : E.emap (a ≫ a') (b ≫ b') = E.emap a b ≫ E.emap a' b' := by
  simp [emap]

omit [∀ P, EnoughInjectives (M P)] in
theorem cls_prodHom_moduleMap (a : A ⟶ A') (b : B ⟶ B') :
    gradedPre (E.theta (𝟙 P) (𝟙 Q) A B) (E.extClasses (gradedOf ((Φ.idMap P).app A ≫ a))
        (gradedOf ((Φ.idMap Q).app B ≫ b))) =
      gradedPre (eqToHom (by simp)) (gradedOf ((Φ.idMap _).app _ ≫ E.emap a b)) := by
  rw [E.extClasses_gradedOf, gradedPre_gradedOf, gradedPre_gradedOf]
  refine congrArg gradedOf ?_
  rw [E.emap_comp, ← Category.assoc, ← Category.assoc (eqToHom _)]
  exact congrArg (· ≫ E.emap a b) (E.theta_id P Q A B)

theorem prodHom_moduleMap (a : A ⟶ A') (b : B ⟶ B') :
    E.prodHom ((Φ.moduleMap P).map a) ((Φ.moduleMap Q).map b) =
      (Φ.moduleMap _).map (E.emap a b) :=
  Hom.ext' (E.tmap_id _ _) (E.cls_prodHom_moduleMap a b)

end ExternalSystem

namespace AssociatorSystem

variable {Φ : PullbackSystem M} {E : ExternalSystem Φ} (N : AssociatorSystem E)
  {S : ℕ → ℕ → Type u''} [∀ a b, Category.{v''} (S a b)] (O : ℕ → ℕ → V)
  (L : ∀ a b, S a b ⥤ M (O a b))
  (μ : ∀ a b c, (E.tensor.obj (O b c)).obj (O a b) ⟶ O a c)
  (K : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b),
    Set (∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
      (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n))

/-- **The pairing data of lifted windows**: the classes are the even families along the
multiplications of the given kinds. -/
def classCategory
    (hpent : ∀ X Y Z T : Φ.Classes,
      E.prodHom (𝟙 X) (N.assoc Y Z T) ≫ N.assoc X (E.prodObj Y Z) T ≫
          E.prodHom (N.assoc X Y Z) (𝟙 T) =
        N.assoc X Y (E.prodObj Z T) ≫ N.assoc (E.prodObj X Y) Z T)
    (hpre : ∀ {a b c : ℕ} {Z' Z : S a c} {X : S b c} {Y : S a b} (f : Z' ⟶ Z) {x},
      x ∈ K Z X Y → gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f)) x ∈ K Z' X Y)
    (hpost : ∀ {a b c : ℕ} {Z : S a c} {X X' : S b c} {Y Y' : S a b} (f : X ⟶ X') (g : Y ⟶ Y')
      {x}, x ∈ K Z X Y → gradedPost x (E.emap ((L b c).map f) ((L a b).map g)) ∈ K Z X' Y') :
    Window.ClassCategory S Φ.Classes where
  prod := E.prod
  assoc := N.assocNatTrans
  pentagon X Y Z T := hpent X Y Z T
  incl a b := L a b ⋙ Φ.moduleMap (O a b)
  classes {a b c} Z X Y := {p | ∃ x, ∃ hx : IsEven x, x ∈ K Z X Y ∧
    p = PullbackSystem.classHom (μ a b c) x hx}
  comp_mem f p hp := by
    obtain ⟨x, hx, hK, rfl⟩ := hp
    exact ⟨_, _, hpre f hK, PullbackSystem.moduleMap_comp_classHom _ _ hx⟩
  mem_comp_left {a b c} {Z X X' Y} f p hp := by
    obtain ⟨x, hx, hK, rfl⟩ := hp
    refine ⟨_, hx.gradedPost _, hpost f (𝟙 Y) hK, ?_⟩
    rw [← PullbackSystem.classHom_comp_moduleMap _ hx, ← E.prodHom_moduleMap, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    rfl
  mem_comp_right {a b c} {Z X Y Y'} g p hp := by
    obtain ⟨x, hx, hK, rfl⟩ := hp
    refine ⟨_, hx.gradedPost _, hpost (𝟙 X) g hK, ?_⟩
    rw [← PullbackSystem.classHom_comp_moduleMap _ hx, ← E.prodHom_moduleMap, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    rfl

end AssociatorSystem

end LanglandsSatake
