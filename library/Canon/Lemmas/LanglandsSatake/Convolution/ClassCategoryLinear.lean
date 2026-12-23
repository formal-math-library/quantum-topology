import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesWindows
import Canon.Lemmas.LanglandsSatake.Fibre.PairingLinear
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# The product of windows with universal graded classes is bilinear

When the pairing of lifted windows by graded classes has universal classes, the product of two
windows is given by the universal property. It is additive in each factor when the lifts are
additive, and linear over a ring when the lifts, the inverse images and the external product are
linear: the universal class detects maps into a product, and following it is linear in the map.

## Main results

* `LanglandsSatake.AssociatorSystem.tensor_additive`,
  `LanglandsSatake.AssociatorSystem.tensor_obj_additive`
* `LanglandsSatake.AssociatorSystem.tensor_linear`,
  `LanglandsSatake.AssociatorSystem.tensor_obj_linear`
-/

noncomputable section

universe w v v' v'' u u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

section Graded

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {A B D : C}

theorem add_gradedPre (g g' : A ⟶ B) (y : ∀ j, Ext B D j) :
    gradedPre (g + g') y = gradedPre g y + gradedPre g' y := by
  funext n
  simp [gradedPre, Ext.mk₀_add]

theorem gradedPost_hom_add (x : ∀ i, Ext A B i) (g g' : B ⟶ D) :
    gradedPost x (g + g') = gradedPost x g + gradedPost x g' := by
  funext n
  simp [gradedPost, Ext.mk₀_add]

variable {R : Type*} [CommRing R] [Linear R C]

theorem smul_gradedPre (r : R) (g : A ⟶ B) (y : ∀ j, Ext B D j) :
    gradedPre (r • g) y = r • gradedPre g y := by
  funext n
  simp [gradedPre, Ext.mk₀_smul]

theorem gradedPost_hom_smul (r : R) (x : ∀ i, Ext A B i) (g : B ⟶ D) :
    gradedPost x (r • g) = r • gradedPost x g := by
  funext n
  simp [gradedPost, Ext.mk₀_smul]

end Graded

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]

open PullbackSystem PullbackSystem.Classes

namespace PullbackSystem

theorem cls_eq_of_classHom_eq {Φ : PullbackSystem M} {P W : V} {μ : P ⟶ W} {Z : M W} {K : M P}
    {x y : ∀ n, Ext ((Φ.pull μ).obj Z) K n} (hx : IsEven x) (hy : IsEven y)
    (h : classHom μ x hx = classHom μ y hy) : x = y :=
  eq_of_heq (Hom.mk.inj h).2

end PullbackSystem

namespace AssociatorSystem

variable {Φ : PullbackSystem M} {E : ExternalSystem Φ} {N : AssociatorSystem E}
  {S : ℕ → ℕ → Type u''} [∀ a b, Category.{v''} (S a b)] {O : ℕ → ℕ → V}
  {L : ∀ a b, S a b ⥤ M (O a b)}
  {μ : ∀ a b c, (E.tensor.obj (O b c)).obj (O a b) ⟶ O a c}
  {K : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b),
    Set (∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
      (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n)}
  {hpent : ∀ X Y Z T : Φ.Classes,
    E.prodHom (𝟙 X) (N.assoc Y Z T) ≫ N.assoc X (E.prodObj Y Z) T ≫
        E.prodHom (N.assoc X Y Z) (𝟙 T) =
      N.assoc X Y (E.prodObj Z T) ≫ N.assoc (E.prodObj X Y) Z T}
  {hpre : ∀ {a b c : ℕ} {Z' Z : S a c} {X : S b c} {Y : S a b} (f : Z' ⟶ Z) {x},
    x ∈ K Z X Y → gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f)) x ∈ K Z' X Y}
  {hpost : ∀ {a b c : ℕ} {Z : S a c} {X X' : S b c} {Y Y' : S a b} (f : X ⟶ X') (g : Y ⟶ Y')
    {x}, x ∈ K Z X Y → gradedPost x (E.emap ((L b c).map f) ((L a b).map g)) ∈ K Z X' Y'}
  (U : (N.classCategory O L μ K hpent hpre hpost).pairing.Universal) {a b c : ℕ}

/-- Every universal class is a family along the multiplication. -/
theorem exists_classHom (X : S b c) (Y : S a b) :
    ∃ (ψ : ∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj (U.obj X Y)))
      (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n) (hψ : IsEven ψ),
    (U.class' X Y).1 = classHom (μ a b c) ψ hψ :=
  have ⟨ψ, hψ, _, h⟩ := (U.class' X Y).2
  ⟨ψ, hψ, h⟩

/-- Maps into a product agree when following the universal family by them gives equal families. -/
theorem eq_of_gradedPre_eq {Z : S a c} {X : S b c} {Y : S a b} {f g : Z ⟶ U.obj X Y}
    {ψ : ∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj (U.obj X Y)))
      (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n}
    {hψ : IsEven ψ} (hp : (U.class' X Y).1 = classHom (μ a b c) ψ hψ)
    (h : gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f)) ψ =
      gradedPre ((Φ.pull (μ a b c)).map ((L a c).map g)) ψ) : f = g := by
  refine (U.bijective X Y Z).1 (Subtype.ext ?_)
  change (Φ.moduleMap (O a c)).map ((L a c).map f) ≫ (U.class' X Y).1 =
    (Φ.moduleMap (O a c)).map ((L a c).map g) ≫ (U.class' X Y).1
  refine ((congrArg (_ ≫ ·) hp).trans (moduleMap_comp_classHom _ _ hψ)).trans ?_
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) hp).trans (moduleMap_comp_classHom _ _ hψ)).symm
  congr 1

/-- The universal family followed by the lift of a map on the left factor. -/
theorem gradedPre_mapL {X X' : S b c} {Y : S a b} (f : X ⟶ X')
    {ψ : ∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj (U.obj X Y)))
      (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n}
    {hψ : IsEven ψ} (hp : (U.class' X Y).1 = classHom (μ a b c) ψ hψ)
    {ψ' : ∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj (U.obj X' Y)))
      (((E.ext _ _).obj ((L b c).obj X')).obj ((L a b).obj Y)) n}
    {hψ' : IsEven ψ'} (hp' : (U.class' X' Y).1 = classHom (μ a b c) ψ' hψ') :
    gradedPre ((Φ.pull (μ a b c)).map ((L a c).map (U.mapL f Y))) ψ' =
      gradedPost ψ (E.emap ((L b c).map f) ((L a b).map (𝟙 Y))) := by
  refine cls_eq_of_classHom_eq (hψ'.gradedPre _) (hψ.gradedPost _) ?_
  have h : (Φ.moduleMap (O a c)).map ((L a c).map (U.mapL f Y)) ≫ (U.class' X' Y).1 =
      (U.class' X Y).1 ≫ (E.prod.map ((Φ.moduleMap _).map ((L b c).map f))).app _ :=
    congrArg Subtype.val (U.pre_lift _)
  refine (moduleMap_comp_classHom _ _ hψ').symm.trans
    ((congrArg (_ ≫ ·) hp'.symm).trans (h.trans ?_))
  refine Eq.trans ?_ (classHom_comp_moduleMap _ hψ _)
  refine (congrArg (· ≫ _) hp).trans (congrArg (classHom (μ a b c) ψ hψ ≫ ·) ?_)
  refine Eq.trans ?_ (E.prodHom_moduleMap _ _)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- The universal family followed by the lift of a map on the right factor. -/
theorem gradedPre_mapR {X : S b c} {Y Y' : S a b} (g : Y ⟶ Y')
    {ψ : ∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj (U.obj X Y)))
      (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n}
    {hψ : IsEven ψ} (hp : (U.class' X Y).1 = classHom (μ a b c) ψ hψ)
    {ψ' : ∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj (U.obj X Y')))
      (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y')) n}
    {hψ' : IsEven ψ'} (hp' : (U.class' X Y').1 = classHom (μ a b c) ψ' hψ') :
    gradedPre ((Φ.pull (μ a b c)).map ((L a c).map (U.mapR X g))) ψ' =
      gradedPost ψ (E.emap ((L b c).map (𝟙 X)) ((L a b).map g)) := by
  refine cls_eq_of_classHom_eq (hψ'.gradedPre _) (hψ.gradedPost _) ?_
  have h : (Φ.moduleMap (O a c)).map ((L a c).map (U.mapR X g)) ≫ (U.class' X Y').1 =
      (U.class' X Y).1 ≫ (E.prod.obj _).map ((Φ.moduleMap _).map ((L a b).map g)) :=
    congrArg Subtype.val (U.pre_lift _)
  refine (moduleMap_comp_classHom _ _ hψ').symm.trans
    ((congrArg (_ ≫ ·) hp'.symm).trans (h.trans ?_))
  refine Eq.trans ?_ (classHom_comp_moduleMap _ hψ _)
  refine (congrArg (· ≫ _) hp).trans (congrArg (classHom (μ a b c) ψ hψ ≫ ·) ?_)
  refine Eq.trans ?_ (E.prodHom_moduleMap _ _)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

variable [∀ a b, Preadditive (S a b)] [∀ a b, (L a b).Additive]

/-- **The product is additive in the left factor.** -/
theorem tensor_additive (a b c : ℕ) : (U.product.tensor a b c).Additive := by
  refine ⟨fun {X X' f f'} => NatTrans.ext (funext fun Y => ?_)⟩
  obtain ⟨ψ, hψ, hp⟩ := exists_classHom U X Y
  obtain ⟨ψ', hψ', hp'⟩ := exists_classHom U X' Y
  change U.mapL (f + f') Y = U.mapL f Y + U.mapL f' Y
  refine eq_of_gradedPre_eq U hp' ?_
  simp only [Functor.map_add, add_gradedPre, gradedPre_mapL U _ hp hp']
  rw [← gradedPost_hom_add, ExternalSystem.emap, ExternalSystem.emap, ExternalSystem.emap,
    ← Preadditive.add_comp]
  exact congrArg (fun m => gradedPost ψ (m ≫ _))
    (((E.ext _ _).flip.obj _).map_add (f := (L b c).map f) (g := (L b c).map f'))

/-- **The product is additive in the right factor.** -/
theorem tensor_obj_additive (a b c : ℕ) (X : S b c) :
    ((U.product.tensor a b c).obj X).Additive := by
  refine ⟨fun {Y Y' g g'} => ?_⟩
  obtain ⟨ψ, hψ, hp⟩ := exists_classHom U X Y
  obtain ⟨ψ', hψ', hp'⟩ := exists_classHom U X Y'
  change U.mapR X (g + g') = U.mapR X g + U.mapR X g'
  refine eq_of_gradedPre_eq U hp' ?_
  simp only [Functor.map_add, add_gradedPre, gradedPre_mapR U _ hp hp']
  simp only [ExternalSystem.emap, Functor.map_add, Preadditive.comp_add, gradedPost_hom_add]

variable {R : Type*} [CommRing R] [∀ P, Linear R (M P)] [∀ a b, Linear R (S a b)]
  [∀ a b, (L a b).Linear R] [∀ {P W : V} (f : P ⟶ W), Functor.Linear R (Φ.pull f)]

omit [∀ a b, (L a b).Additive] in
/-- **The product is linear in the left factor.** -/
theorem tensor_linear [∀ {P Q : V} (B : M Q), Functor.Linear R ((E.ext P Q).flip.obj B)]
    (a b c : ℕ) : (U.product.tensor a b c).Linear R := by
  refine ⟨fun {X X'} f r => NatTrans.ext (funext fun Y => ?_)⟩
  obtain ⟨ψ, hψ, hp⟩ := exists_classHom U X Y
  obtain ⟨ψ', hψ', hp'⟩ := exists_classHom U X' Y
  change U.mapL (r • f) Y = r • U.mapL f Y
  refine eq_of_gradedPre_eq U hp' ?_
  simp only [Functor.map_smul, smul_gradedPre, gradedPre_mapL U _ hp hp']
  rw [← gradedPost_hom_smul]
  refine congrArg (gradedPost ψ) ?_
  simp only [ExternalSystem.emap, ← Linear.smul_comp]
  exact congrArg (· ≫ _) (((E.ext _ _).flip.obj _).map_smul r ((L b c).map f))

omit [∀ a b, (L a b).Additive] in
/-- **The product is linear in the right factor.** -/
theorem tensor_obj_linear [∀ {P Q : V} (A : M P), Functor.Linear R ((E.ext P Q).obj A)]
    (a b c : ℕ) (X : S b c) : ((U.product.tensor a b c).obj X).Linear R := by
  refine ⟨fun {Y Y'} g r => ?_⟩
  obtain ⟨ψ, hψ, hp⟩ := exists_classHom U X Y
  obtain ⟨ψ', hψ', hp'⟩ := exists_classHom U X Y'
  change U.mapR X (r • g) = r • U.mapR X g
  refine eq_of_gradedPre_eq U hp' ?_
  simp only [Functor.map_smul, smul_gradedPre, gradedPre_mapR U _ hp hp']
  rw [← gradedPost_hom_smul]
  simp only [ExternalSystem.emap, Functor.map_smul, Linear.comp_smul]

end AssociatorSystem

end LanglandsSatake
