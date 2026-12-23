import Canon.Lemmas.LanglandsSatake.Convolution.GradedClasses

/-!
# Products of graded classes

An external product of modules on products of spaces that is exact in each variable and comes with
comparisons `(f × g)^* (A ⊠ B) ⟶ f^* A ⊠ g^* B` compatible with composition makes the category of
graded classes a category with a bifunctor: the product of two families of classes is the product
of their images.

## Main definitions

* `LanglandsSatake.ExternalSystem`, `LanglandsSatake.ExternalSystem.prod`.
-/

noncomputable section

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)]

/-- An external product exact in each variable, compatible with inverse images. -/
structure ExternalSystem (Φ : PullbackSystem M) where
  /-- The product of spaces. -/
  tensor : V ⥤ V ⥤ V
  /-- The external product. -/
  ext (P Q : V) : M P ⥤ M Q ⥤ M ((tensor.obj P).obj Q)
  additive_obj {P Q : V} (A : M P) : ((ext P Q).obj A).Additive
  preservesFiniteLimits_obj {P Q : V} (A : M P) : PreservesFiniteLimits ((ext P Q).obj A)
  preservesFiniteColimits_obj {P Q : V} (A : M P) : PreservesFiniteColimits ((ext P Q).obj A)
  additive_flip {P Q : V} (B : M Q) : ((ext P Q).flip.obj B).Additive
  preservesFiniteLimits_flip {P Q : V} (B : M Q) : PreservesFiniteLimits ((ext P Q).flip.obj B)
  preservesFiniteColimits_flip {P Q : V} (B : M Q) :
    PreservesFiniteColimits ((ext P Q).flip.obj B)
  /-- The comparison over a product of two maps. -/
  theta {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) (A : M U) (B : M W) :
    (Φ.pull ((tensor.map f).app Q ≫ (tensor.obj U).map g)).obj (((ext U W).obj A).obj B) ⟶
      ((ext P Q).obj ((Φ.pull f).obj A)).obj ((Φ.pull g).obj B)
  theta_naturality_left {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) {A A' : M U} (a : A ⟶ A')
    (B : M W) :
    (Φ.pull ((tensor.map f).app Q ≫ (tensor.obj U).map g)).map (((ext U W).map a).app B) ≫
        theta f g A' B =
      theta f g A B ≫ ((ext P Q).map ((Φ.pull f).map a)).app _
  theta_naturality_right {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) (A : M U) {B B' : M W}
    (b : B ⟶ B') :
    (Φ.pull ((tensor.map f).app Q ≫ (tensor.obj U).map g)).map (((ext U W).obj A).map b) ≫
        theta f g A B' =
      theta f g A B ≫ ((ext P Q).obj _).map ((Φ.pull g).map b)
  theta_id (P Q : V) (A : M P) (B : M Q) :
    theta (𝟙 P) (𝟙 Q) A B ≫ ((ext P Q).map ((Φ.idMap P).app A)).app _ ≫
        ((ext P Q).obj A).map ((Φ.idMap Q).app B) =
      eqToHom (by simp) ≫ (Φ.idMap _).app _
  theta_comp {P' P U Q' Q W : V} (f' : P' ⟶ P) (f : P ⟶ U) (g' : Q' ⟶ Q) (g : Q ⟶ W) (A : M U)
    (B : M W)
    (e : ((tensor.map f').app Q' ≫ (tensor.obj P).map g') ≫
        (tensor.map f).app Q ≫ (tensor.obj U).map g =
      (tensor.map (f' ≫ f)).app Q' ≫ (tensor.obj U).map (g' ≫ g)) :
    theta (f' ≫ f) (g' ≫ g) A B ≫
        ((ext P' Q').map ((Φ.compMap f' f _ rfl).app A)).app _ ≫
          ((ext P' Q').obj _).map ((Φ.compMap g' g _ rfl).app B) =
      (Φ.compMap _ _ _ e).app _ ≫ (Φ.pull _).map (theta f g A B) ≫ theta f' g' _ _

namespace ExternalSystem

variable {Φ : PullbackSystem M} (E : ExternalSystem Φ)

instance {P Q : V} (A : M P) : ((E.ext P Q).obj A).Additive := E.additive_obj A

instance {P Q : V} (A : M P) : PreservesFiniteLimits ((E.ext P Q).obj A) :=
  E.preservesFiniteLimits_obj A

instance {P Q : V} (A : M P) : PreservesFiniteColimits ((E.ext P Q).obj A) :=
  E.preservesFiniteColimits_obj A

instance {P Q : V} (B : M Q) : ((E.ext P Q).flip.obj B).Additive := E.additive_flip B

instance {P Q : V} (B : M Q) : PreservesFiniteLimits ((E.ext P Q).flip.obj B) :=
  E.preservesFiniteLimits_flip B

instance {P Q : V} (B : M Q) : PreservesFiniteColimits ((E.ext P Q).flip.obj B) :=
  E.preservesFiniteColimits_flip B

/-- The product of two maps of spaces. -/
abbrev tmap {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) :
    (E.tensor.obj P).obj Q ⟶ (E.tensor.obj U).obj W :=
  (E.tensor.map f).app Q ≫ (E.tensor.obj U).map g

theorem tmap_id (P Q : V) : E.tmap (𝟙 P) (𝟙 Q) = 𝟙 _ := by
  simp [tmap]

theorem tmap_comp {P' P U Q' Q W : V} (f' : P' ⟶ P) (f : P ⟶ U) (g' : Q' ⟶ Q) (g : Q ⟶ W) :
    E.tmap f' g' ≫ E.tmap f g = E.tmap (f' ≫ f) (g' ≫ g) := by
  simp [tmap]

/-- The external product of two maps of modules. -/
abbrev emap {P Q : V} {A A' : M P} {B B' : M Q} (a : A ⟶ A') (b : B ⟶ B') :
    ((E.ext P Q).obj A).obj B ⟶ ((E.ext P Q).obj A').obj B' :=
  ((E.ext P Q).map a).app B ≫ ((E.ext P Q).obj A').map b

variable [∀ P, HasExt.{w} (M P)]

/-- The external product of two families of classes. -/
def extClasses {P Q : V} {A A' : M P} {B B' : M Q} (x : ∀ i, Ext A A' i) (y : ∀ j, Ext B B' j) :
    ∀ n, Ext (((E.ext P Q).obj A).obj B) (((E.ext P Q).obj A').obj B') n :=
  gradedComp (gradedMap ((E.ext P Q).flip.obj B) x) (gradedMap ((E.ext P Q).obj A') y)

theorem isEven_extClasses {P Q : V} {A A' : M P} {B B' : M Q} {x : ∀ i, Ext A A' i}
    {y : ∀ j, Ext B B' j} (hx : IsEven x) (hy : IsEven y) : IsEven (E.extClasses x y) :=
  (hx.gradedMap _).gradedComp (hy.gradedMap _)

theorem extClasses_gradedOf {P Q : V} {A A' : M P} {B B' : M Q} (a : A ⟶ A') (b : B ⟶ B') :
    E.extClasses (gradedOf a) (gradedOf b) = gradedOf (E.emap a b) := by
  rw [extClasses, gradedMap_gradedOf, gradedMap_gradedOf, gradedOf_gradedComp, gradedPre_gradedOf]
  rfl

variable [∀ P, EnoughInjectives (M P)]

theorem extClasses_gradedComp {P Q : V} {A A' A'' : M P} {B B' B'' : M Q}
    {x : ∀ i, Ext A A' i} {x' : ∀ i, Ext A' A'' i} {y : ∀ j, Ext B B' j} (y' : ∀ j, Ext B' B'' j)
    (hy : IsEven y) :
    E.extClasses (gradedComp x x') (gradedComp y y') =
      gradedComp (E.extClasses x y) (E.extClasses x' y') := by
  rw [extClasses, gradedMap_gradedComp, gradedMap_gradedComp, gradedComp_assoc,
    ← gradedComp_assoc (gradedMap _ x'), gradedMap_interchange (E.ext P Q) (Or.inr hy)]
  simp only [extClasses, gradedComp_assoc]

theorem extClasses_gradedPre {P Q : V} {A₀ A A' : M P} {B₀ B B' : M Q} (a : A₀ ⟶ A) (b : B₀ ⟶ B)
    (x : ∀ i, Ext A A' i) (y : ∀ j, Ext B B' j) :
    E.extClasses (gradedPre a x) (gradedPre b y) = gradedPre (E.emap a b) (E.extClasses x y) := by
  rw [← gradedOf_gradedComp, ← gradedOf_gradedComp b, E.extClasses_gradedComp _ (isEven_gradedOf b),
    E.extClasses_gradedOf, gradedOf_gradedComp]

/-- The comparison over a product of maps carries products of classes to products. -/
theorem theta_extClasses {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) {A A' : M U} {B B' : M W}
    (x : ∀ i, Ext A A' i) (y : ∀ j, Ext B B' j) :
    gradedPost (gradedMap (Φ.pull (E.tmap f g)) (E.extClasses x y)) (E.theta f g A' B') =
      gradedPre (E.theta f g A B)
        (E.extClasses (gradedMap (Φ.pull f) x) (gradedMap (Φ.pull g) y)) := by
  rw [extClasses, gradedMap_gradedComp, ← gradedComp_gradedPost,
    gradedMap_square ((E.ext U W).obj A') (Φ.pull (E.tmap f g)) (Φ.pull g) ((E.ext P Q).obj _)
      { app := fun B => E.theta f g A' B
        naturality := fun _ _ b => E.theta_naturality_right f g A' b } y,
    ← gradedPost_gradedComp,
    gradedMap_square ((E.ext U W).flip.obj B) (Φ.pull (E.tmap f g)) (Φ.pull f)
      ((E.ext P Q).flip.obj _)
      { app := fun A => E.theta f g A B
        naturality := fun _ _ a => E.theta_naturality_left f g a B } x,
    gradedPre_gradedComp]
  rfl

open PullbackSystem PullbackSystem.Classes

/-- The product of two objects. -/
abbrev prodObj (X Y : Φ.Classes) : Φ.Classes :=
  ⟨(E.tensor.obj X.space).obj Y.space, ((E.ext X.space Y.space).obj X.module).obj Y.module⟩

/-- The product of two maps. -/
def prodHom {X X' Y Y' : Φ.Classes} (f : X ⟶ X') (g : Y ⟶ Y') :
    E.prodObj X Y ⟶ E.prodObj X' Y' where
  base := E.tmap (Hom.base f) (Hom.base g)
  cls := gradedPre (E.theta (Hom.base f) (Hom.base g) X.module Y.module)
    (E.extClasses (Hom.cls f) (Hom.cls g))
  even := (E.isEven_extClasses (Hom.even f) (Hom.even g)).gradedPre _

omit [∀ P, EnoughInjectives (M P)] in
theorem theta_id_cls (P Q : V) (A : M P) (B : M Q) :
    gradedPre (E.theta (𝟙 P) (𝟙 Q) A B)
        (E.extClasses (gradedOf ((Φ.idMap P).app A)) (gradedOf ((Φ.idMap Q).app B))) =
      gradedPre (eqToHom (by simp))
        (gradedOf ((Φ.idMap ((E.tensor.obj P).obj Q)).app (((E.ext P Q).obj A).obj B))) := by
  rw [E.extClasses_gradedOf, gradedPre_gradedOf, gradedPre_gradedOf, emap]
  exact congrArg gradedOf (E.theta_id P Q A B)

theorem prodHom_id (X Y : Φ.Classes) : E.prodHom (𝟙 X) (𝟙 Y) = 𝟙 (E.prodObj X Y) :=
  Hom.ext' (E.tmap_id _ _) (E.theta_id_cls X.space Y.space X.module Y.module)

theorem theta_comp_cls {P'' P' P Q'' Q' Q : V} (a : P' ⟶ P) (a' : P'' ⟶ P') (b : Q' ⟶ Q)
    (b' : Q'' ⟶ Q') {A : M P} {A' : M P'} {A'' : M P''} {B : M Q} {B' : M Q'} {B'' : M Q''}
    (x : ∀ i, Ext ((Φ.pull a).obj A) A' i) (x' : ∀ i, Ext ((Φ.pull a').obj A') A'' i)
    {y : ∀ j, Ext ((Φ.pull b).obj B) B' j} (hy : IsEven y)
    (y' : ∀ j, Ext ((Φ.pull b').obj B') B'' j) :
    gradedPre (E.theta (a' ≫ a) (b' ≫ b) A B)
      (E.extClasses (gradedComp (gradedPre ((Φ.compMap a' a _ rfl).app A)
        (gradedMap (Φ.pull a') x)) x')
        (gradedComp (gradedPre ((Φ.compMap b' b _ rfl).app B) (gradedMap (Φ.pull b') y)) y')) =
    gradedPre (eqToHom (by rw [E.tmap_comp]))
      (gradedComp (gradedPre ((Φ.compMap (E.tmap a' b') (E.tmap a b) _ rfl).app _)
        (gradedMap (Φ.pull (E.tmap a' b')) (gradedPre (E.theta a b A B) (E.extClasses x y))))
        (gradedPre (E.theta a' b' A' B') (E.extClasses x' y'))) := by
  rw [E.extClasses_gradedComp _ ((hy.gradedMap _).gradedPre _), E.extClasses_gradedPre,
    gradedMap_gradedPre, ← gradedPost_gradedComp, gradedPre_gradedPre, gradedPre_gradedPost,
    E.theta_extClasses, gradedPre_gradedPre, gradedPre_gradedComp, gradedPre_gradedComp,
    gradedPre_gradedPre, gradedPre_gradedPre]
  congr 1
  rw [Φ.compMap_congr (E.tmap a' b') (E.tmap a b) rfl (E.tmap_comp a' a b' b),
    E.theta_comp a' a b' b A B (E.tmap_comp a' a b' b)]
  simp

theorem prodHom_comp {X X' X'' Y Y' Y'' : Φ.Classes} (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y')
    (g' : Y' ⟶ Y'') : E.prodHom (f ≫ f') (g ≫ g') = E.prodHom f g ≫ E.prodHom f' g' :=
  Hom.ext' (E.tmap_comp _ _ _ _).symm
    (E.theta_comp_cls (Hom.base f) (Hom.base f') (Hom.base g) (Hom.base g') (Hom.cls f)
      (Hom.cls f') (Hom.even g) (Hom.cls g'))

/-- **The product of the category of graded classes.** -/
def prod : Φ.Classes ⥤ Φ.Classes ⥤ Φ.Classes where
  obj X :=
    { obj := E.prodObj X
      map := fun g => E.prodHom (𝟙 X) g
      map_id := fun _ => E.prodHom_id X _
      map_comp := fun g g' => by rw [← E.prodHom_comp, Category.id_comp] }
  map f :=
    { app := fun Y => E.prodHom f (𝟙 Y)
      naturality := fun _ _ g => by
        dsimp only
        rw [← E.prodHom_comp, ← E.prodHom_comp, Category.id_comp, Category.comp_id,
          Category.id_comp, Category.comp_id] }
  map_id X := by
    ext Y
    exact E.prodHom_id X Y
  map_comp f f' := by
    ext Y
    dsimp only [NatTrans.comp_app]
    rw [← E.prodHom_comp, Category.id_comp]

/-- A product of maps is the product on the right after the product on the left. -/
theorem prodHom_eq {X X' Y Y' : Φ.Classes} (f : X ⟶ X') (g : Y ⟶ Y') :
    E.prodHom f g = (E.prod.map f).app Y ≫ (E.prod.obj X').map g := by
  refine Eq.trans ?_ (E.prodHom_comp f (𝟙 X') (𝟙 Y) g)
  rw [Category.comp_id, Category.id_comp]

end ExternalSystem

end LanglandsSatake
