import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.CentralWords
import Canon.Lemmas.Links5.ReverseCenter
import Canon.Lemmas.TensorCat.Centralizer
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# The free 3-category on a central multifusion category

Let `B₀` and `B₁` be braided multifusion categories that act centrally on a multifusion category
`C`, from the two sides.  The words of `B₀`, `C` and `B₁` are the 2-morphisms of a linear Gray
category with objects `0` and `1`, one 1-morphism from `0` to `1` and no 1-morphism from `1` to `0`.

## Main definition

* `FurtherNotions.MugerFibre.oneWay J₀ J₁`: this linear Gray category.
-/

universe w u

open CategoryTheory MonoidalCategory DouglasReutter HigherFusion
  HigherFusion.LinearTwoCat TensorCat ShortProofs.HigherFusion.WittVertices

namespace TensorCat.DrinfeldCenter

variable {E : Type*} [Category E] [MonoidalCategory E] {X Y Z : DrinfeldCenter E}

/-- The half-braiding of an object that equals a tensor product. -/
theorem halfBraiding_of_eq_tensor (h : X = Y ⊗ Z) (U : E) : (halfBraiding X U).hom =
    eqToHom (by rw [h]; rfl) ≫
      (α_ ((DrinfeldCenter.forget E).obj Y) ((DrinfeldCenter.forget E).obj Z) U).hom ≫
      (DrinfeldCenter.forget E).obj Y ◁ (halfBraiding Z U).hom ≫ (α_ _ _ _).inv ≫
      (halfBraiding Y U).hom ▷ (DrinfeldCenter.forget E).obj Z ≫ (α_ _ _ _).hom ≫
      eqToHom (by rw [h]; rfl) := by
  subst h
  exact (halfBraiding_tensorObj Y Z U).trans ((Category.id_comp _).trans (congrArg (_ ≫ ·)
    (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _)))))).symm

/-- The inverse of the half-braiding of an object that equals a tensor product. -/
theorem halfBraiding_of_eq_tensor_inv (h : X = Y ⊗ Z) (U : E) : (halfBraiding X U).inv =
    eqToHom (by rw [h]; rfl) ≫
      (α_ U ((DrinfeldCenter.forget E).obj Y) ((DrinfeldCenter.forget E).obj Z)).inv ≫
      (halfBraiding Y U).inv ▷ (DrinfeldCenter.forget E).obj Z ≫ (α_ _ _ _).hom ≫
      (DrinfeldCenter.forget E).obj Y ◁ (halfBraiding Z U).inv ≫ (α_ _ _ _).inv ≫
      eqToHom (by rw [h]; rfl) := by
  subst h
  exact (Published5Lemmas.center_tensor_β_inv Y Z U).trans ((Category.id_comp _).trans
    (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      (Category.comp_id _)))))).symm

end TensorCat.DrinfeldCenter

namespace FurtherNotions.MugerFibre

/-- The linear 2-category without objects. -/
def emptyTwoCat (k : Type w) [Field k] : LinearTwoCat.{w, u} k :=
  letI (a b : LocallyDiscrete (Discrete PEmpty.{u + 1})) : Preadditive (a ⟶ b) := a.as.as.elim
  letI (a b : LocallyDiscrete (Discrete PEmpty.{u + 1})) : Linear k (a ⟶ b) := a.as.as.elim
  { Obj := LocallyDiscrete (Discrete PEmpty.{u + 1})
    locallyLinear :=
      { homFinite := fun a => a.as.as.elim
        whiskerLeft_add := fun {a} => a.as.as.elim
        whiskerLeft_smul := fun {a} => a.as.as.elim
        add_whiskerRight := fun {a} => a.as.as.elim
        smul_whiskerRight := fun {a} => a.as.as.elim } }

instance (k : Type w) [Field k] : IsEmpty (emptyTwoCat.{w, u} k) := ⟨fun a => a.as.as.elim⟩

instance (k : Type w) [Field k] (a b : emptyTwoCat.{w, u} k) : IsEmpty (a ⟶ b) := isEmptyElim a

/-- The only 2-functor from the linear 2-category without objects. -/
def emptyFun {k : Type w} [Field k] (B : LinearTwoCat.{w, u} k) (f : emptyTwoCat k → B) :
    LinearTwoFun (emptyTwoCat k) B f where
  map a := isEmptyElim a
  linear a := isEmptyElim a
  map_id a := isEmptyElim a
  map_comp {a} := (IsEmpty.false a).elim
  map_whiskerLeft {a} := (IsEmpty.false a).elim
  map_whiskerRight {a} := (IsEmpty.false a).elim

section

variable (k : Type w) [Field k]
  (B₀ : Type u) [Category.{u} B₀] [Preadditive B₀] [Linear k B₀] [MonoidalCategory B₀]
  [RightRigidCategory B₀] [IsMultifusion k B₀]
  (C : Type u) [Category.{u} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [IsMultifusion k C]
  (B₁ : Type u) [Category.{u} B₁] [Preadditive B₁] [Linear k B₁] [MonoidalCategory B₁]
  [RightRigidCategory B₁] [IsMultifusion k B₁]

/-- The 2-categories of 1-morphisms. -/
abbrev oneWayHom : Fin 2 → Fin 2 → LinearTwoCat.{w, u} k
  | 0, 0 => positiveTwoCat B₀ k
  | 0, 1 => positiveTwoCat C k
  | 1, 0 => emptyTwoCat k
  | 1, 1 => positiveTwoCat B₁ k

/-- The units. -/
def oneWayUnit : ∀ i, oneWayHom k B₀ C B₁ i i
  | 0 => (⟨⟩ : PositiveDeloop B₀)
  | 1 => (⟨⟩ : PositiveDeloop B₁)

/-- The composites of 1-morphisms. -/
def oneWayTensor : ∀ {i j l : Fin 2}, oneWayHom k B₀ C B₁ i j → oneWayHom k B₀ C B₁ j l →
    oneWayHom k B₀ C B₁ i l
  | 0, _, 0 => fun _ _ => (⟨⟩ : PositiveDeloop B₀)
  | 0, _, 1 => fun _ _ => (⟨⟩ : PositiveDeloop C)
  | 1, _, 1 => fun _ _ => (⟨⟩ : PositiveDeloop B₁)
  | 1, 0, 0 => fun a _ => isEmptyElim a
  | 1, 1, 0 => fun _ b => isEmptyElim b

instance : ∀ i j, Subsingleton (oneWayHom k B₀ C B₁ i j)
  | 0, 0 => ⟨fun _ _ => rfl⟩
  | 0, 1 => ⟨fun _ _ => rfl⟩
  | 1, 0 => inferInstanceAs (Subsingleton (emptyTwoCat k))
  | 1, 1 => ⟨fun _ _ => rfl⟩

end

variable {k : Type w} [Field k]
  {B₀ : Type u} [Category.{u} B₀] [MonoidalCategory B₀] [RightRigidCategory B₀]
  {C : Type u} [Category.{u} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [IsMultifusion k C]
  {B₁ : Type u} [Category.{u} B₁] [MonoidalCategory B₁] [RightRigidCategory B₁]
  {x : positiveTwoCat C k} (J₀ : B₀ ⥤ DrinfeldCenter (x ⟶ x)) [J₀.Monoidal]
  (J₁ : B₁ ⥤ DrinfeldCenter (x ⟶ x)) [J₁.Monoidal]

/-- Two functors to the centre whose values centralise each other have inverse half-braidings with
each other, also at words. -/
theorem halfBraiding_centralWord (hJ : ∀ a b, Centralize (J₁.obj a) (J₀.obj b)) (f : SignedWord B₀)
    (g : SignedWord B₁) :
    (DrinfeldCenter.halfBraiding ((centralWord J₁).obj g)
        ((DrinfeldCenter.forget (x ⟶ x)).obj ((centralWord J₀).obj f))).inv =
      (DrinfeldCenter.halfBraiding ((centralWord J₀).obj f)
        ((DrinfeldCenter.forget (x ⟶ x)).obj ((centralWord J₁).obj g))).hom :=
  have e : (DrinfeldCenter.forget (x ⟶ x)).mapIso
      (β_ ((centralWord J₁).obj g) ((centralWord J₀).obj f)) =
      DrinfeldCenter.halfBraiding ((centralWord J₁).obj g)
        ((DrinfeldCenter.forget (x ⟶ x)).obj ((centralWord J₀).obj f)) := Iso.ext rfl
  (congrArg Iso.inv e).symm.trans (congrArg (DrinfeldCenter.forget (x ⟶ x)).map
    ((centralize_congr ((centralWordIso J₁).app g) ((centralWordIso J₀).app f)).1
      (hJ _ _)).braiding_hom_eq_inv.symm)

variable [Preadditive B₀] [Linear k B₀] [IsMultifusion k B₀]
  [(J₀ ⋙ DrinfeldCenter.forget (x ⟶ x)).Additive]
  [(J₀ ⋙ DrinfeldCenter.forget (x ⟶ x)).Linear k]
  [Preadditive B₁] [Linear k B₁] [IsMultifusion k B₁]
  [(J₁ ⋙ DrinfeldCenter.forget (x ⟶ x)).Additive]
  [(J₁ ⋙ DrinfeldCenter.forget (x ⟶ x)).Linear k]

/-- Composing on the left with a 1-morphism. -/
noncomputable def oneWayLeft : ∀ {i j l : Fin 2} (a : oneWayHom k B₀ C B₁ i j),
    LinearTwoFun (oneWayHom k B₀ C B₁ j l) (oneWayHom k B₀ C B₁ i l) (oneWayTensor k B₀ C B₁ a)
  | 0, 0, 0 => fun _ => positiveTensorWith B₀ k _
  | 0, 0, 1 => fun _ => positiveTensorWith C k _
  | 0, 1, 0 => fun _ => emptyFun _ _
  | 0, 1, 1 => fun _ => centralFun J₁
  | 1, 0, 0 => fun a => isEmptyElim a
  | 1, 0, 1 => fun a => isEmptyElim a
  | 1, 1, 0 => fun _ => emptyFun _ _
  | 1, 1, 1 => fun _ => positiveTensorWith B₁ k _

/-- Composing on the right with a 1-morphism. -/
noncomputable def oneWayRight : ∀ {i j l : Fin 2} (b : oneWayHom k B₀ C B₁ j l),
    LinearTwoFun (oneWayHom k B₀ C B₁ i j) (oneWayHom k B₀ C B₁ i l)
      (fun a => oneWayTensor k B₀ C B₁ a b)
  | 0, 0, 0 => fun _ => positiveTensorWith B₀ k _
  | 0, 0, 1 => fun _ => centralFun J₀
  | 0, 1, 0 => fun b => isEmptyElim b
  | 0, 1, 1 => fun _ => positiveTensorWith C k _
  | 1, 0, 0 => fun _ => emptyFun _ _
  | 1, 0, 1 => fun _ => emptyFun _ _
  | 1, 1, 0 => fun b => isEmptyElim b
  | 1, 1, 1 => fun _ => positiveTensorWith B₁ k _

/-- There is no 1-morphism back. -/
theorem not_nonempty_emptyTwoCat : ¬ Nonempty (emptyTwoCat.{w, u} k) := fun ⟨a⟩ => a.as.as.elim

variable [BraidedCategory B₀] [BraidedCategory B₁]

/-- The interchange, by braidings and half-braidings. -/
noncomputable def oneWayInterchange : ∀ {i j l : Fin 2} {a a' : oneWayHom k B₀ C B₁ i j}
    {b b' : oneWayHom k B₀ C B₁ j l} (f : a ⟶ a') (g : b ⟶ b'),
    ((oneWayRight J₀ b).map a a').obj f ≫ ((oneWayLeft J₁ a').map b b').obj g ≅
      ((oneWayLeft J₁ a).map b b').obj g ≫ ((oneWayRight J₀ b').map a a').obj f
  | 0, 0, 0 => fun f g => (BraidedCategory.braiding (C := PositiveWord B₀) g f).symm
  | 0, 0, 1 => fun f g => DrinfeldCenter.halfBraiding ((centralWord J₀).obj f.obj) g
  | 0, 1, 0 => fun _ g => isEmptyElim g
  | 0, 1, 1 => fun f g => (DrinfeldCenter.halfBraiding ((centralWord J₁).obj g.obj) f).symm
  | 1, 0, 0 => fun f _ => isEmptyElim f
  | 1, 0, 1 => fun f _ => isEmptyElim f
  | 1, 1, 0 => fun _ g => isEmptyElim g
  | 1, 1, 1 => fun f g => (BraidedCategory.braiding (C := PositiveWord B₁) g f).symm

/-- The free linear Gray category on a multifusion category `C`, on which braided multifusion
categories `B₀` and `B₁` act centrally from the two sides: the 2-morphisms are the words of `B₀`,
`C` and `B₁`. -/
noncomputable def oneWay {k : Type w} [Field k]
    {B₀ : Type u} [Category.{u} B₀] [Preadditive B₀] [Linear k B₀] [MonoidalCategory B₀]
    [RightRigidCategory B₀] [IsMultifusion k B₀] [BraidedCategory B₀]
    {C : Type u} [Category.{u} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] [IsMultifusion k C]
    {B₁ : Type u} [Category.{u} B₁] [Preadditive B₁] [Linear k B₁] [MonoidalCategory B₁]
    [RightRigidCategory B₁] [IsMultifusion k B₁] [BraidedCategory B₁]
    {x : positiveTwoCat C k} (J₀ : B₀ ⥤ DrinfeldCenter (x ⟶ x)) [J₀.Monoidal]
    [(J₀ ⋙ DrinfeldCenter.forget (x ⟶ x)).Additive]
    [(J₀ ⋙ DrinfeldCenter.forget (x ⟶ x)).Linear k]
    (J₁ : B₁ ⥤ DrinfeldCenter (x ⟶ x)) [J₁.Braided]
    [(J₁ ⋙ DrinfeldCenter.forget (x ⟶ x)).Additive]
    [(J₁ ⋙ DrinfeldCenter.forget (x ⟶ x)).Linear k]
    (hJ₀ : ∀ a b : B₀, Functor.LaxMonoidal.μ J₀ a b ≫ J₀.map (β_ b a).inv =
      (β_ (J₀.obj a) (J₀.obj b)).hom ≫ Functor.LaxMonoidal.μ J₀ b a)
    (hJ : ∀ a b, Centralize (J₁.obj a) (J₀.obj b)) : LinearGrayCat.{w, u} k (Fin 2) where
  hom := oneWayHom k B₀ C B₁
  unit := oneWayUnit k B₀ C B₁
  tensor := oneWayTensor k B₀ C B₁
  tensor_assoc _ _ _ := Subsingleton.elim _ _
  unit_tensor _ := Subsingleton.elim _ _
  tensor_unit _ := Subsingleton.elim _ _
  left := oneWayLeft J₁
  right := oneWayRight J₀
  left_unit {i j} x _ := match i, j with
    | 0, 0 => HEq.rfl
    | 0, 1 => HEq.rfl
    | 1, 0 => isEmptyElim x
    | 1, 1 => HEq.rfl
  right_unit {i j} x _ := match i, j with
    | 0, 0 => HEq.rfl
    | 0, 1 => HEq.rfl
    | 1, 0 => isEmptyElim x
    | 1, 1 => HEq.rfl
  left_tensor {i j l m} a b x _ := match i, j, l, m with
    | 0, 0, 0, 0 => HEq.rfl
    | 0, 0, 0, 1 => HEq.rfl
    | 0, 0, 1, 1 => HEq.rfl
    | 0, 1, 1, 1 => HEq.rfl
    | 1, 1, 1, 1 => HEq.rfl
    | 0, 0, 1, 0 => (not_nonempty_emptyTwoCat ⟨x⟩).elim
    | 0, 1, 0, _ => (not_nonempty_emptyTwoCat ⟨b⟩).elim
    | 0, 1, 1, 0 => (not_nonempty_emptyTwoCat ⟨x⟩).elim
    | 1, 0, _, _ => (not_nonempty_emptyTwoCat ⟨a⟩).elim
    | 1, 1, 0, _ => (not_nonempty_emptyTwoCat ⟨b⟩).elim
    | 1, 1, 1, 0 => (not_nonempty_emptyTwoCat ⟨x⟩).elim
  right_tensor {i j l m} a b x _ := match i, j, l, m with
    | 0, 0, 0, 0 => HEq.rfl
    | 0, 0, 0, 1 => HEq.rfl
    | 0, 0, 1, 1 => HEq.rfl
    | 0, 1, 1, 1 => HEq.rfl
    | 1, 1, 1, 1 => HEq.rfl
    | 0, 0, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim
    | 0, 1, 0, _ => (not_nonempty_emptyTwoCat ⟨a⟩).elim
    | 0, 1, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim
    | 1, 0, _, _ => (not_nonempty_emptyTwoCat ⟨x⟩).elim
    | 1, 1, 0, _ => (not_nonempty_emptyTwoCat ⟨a⟩).elim
    | 1, 1, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim
  left_right {i j l m} a b x _ := match i, j, l, m with
    | 0, 0, 0, 0 => HEq.rfl
    | 0, 0, 0, 1 => HEq.rfl
    | 0, 0, 1, 1 => HEq.rfl
    | 0, 1, 1, 1 => HEq.rfl
    | 1, 1, 1, 1 => HEq.rfl
    | 0, 0, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim
    | 0, 1, 0, _ => (not_nonempty_emptyTwoCat ⟨x⟩).elim
    | 0, 1, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim
    | 1, 0, _, _ => (not_nonempty_emptyTwoCat ⟨a⟩).elim
    | 1, 1, 0, _ => (not_nonempty_emptyTwoCat ⟨x⟩).elim
    | 1, 1, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim
  interchange := oneWayInterchange J₀ J₁
  interchange_natural_left {i j l a _ b _ _ _} η g := match i, j, l with
    | 0, 0, 0 => BraidedCategory.braiding_inv_naturality_left (C := PositiveWord B₀) η g
    | 0, 0, 1 => DrinfeldCenter.halfBraiding_comm ((centralWord J₀).map η.hom) g
    | 0, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim
    | 0, 1, 1 => Published5Lemmas.halfBraiding_naturality_inv ((centralWord J₁).obj g.obj).2 η
    | 1, 0, _ => (not_nonempty_emptyTwoCat ⟨a⟩).elim
    | 1, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim
    | 1, 1, 1 => BraidedCategory.braiding_inv_naturality_left (C := PositiveWord B₁) η g
  interchange_natural_right {i j l a _ b _} f _ _ θ := match i, j, l with
    | 0, 0, 0 => BraidedCategory.braiding_inv_naturality_right (C := PositiveWord B₀) f θ
    | 0, 0, 1 => DrinfeldCenter.halfBraiding_naturality ((centralWord J₀).obj f.obj) θ
    | 0, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim
    | 0, 1, 1 => Published5Lemmas.center_comm_inv ((centralWord J₁).map θ.hom) f
    | 1, 0, _ => (not_nonempty_emptyTwoCat ⟨a⟩).elim
    | 1, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim
    | 1, 1, 1 => BraidedCategory.braiding_inv_naturality_right (C := PositiveWord B₁) f θ
  interchange_comp_left {i j l a _ _ b _} f f' g := match i, j, l with
    | 0, 0, 0 => (positiveGray B₀ k).interchange_comp_left (i := 0) (j := 0) (l := 0) f f' g
    | 0, 0, 1 => DrinfeldCenter.halfBraiding_of_eq_tensor (centralWord_tensor J₀ f.obj f'.obj) g
    | 0, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim
    | 0, 1, 1 =>
      (Published5Lemmas.halfBraiding_tensor_inv ((centralWord J₁).obj g.obj).2 f f').trans
      ((Category.id_comp _).trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
        (congrArg (_ ≫ ·) (Category.comp_id _)))))).symm
    | 1, 0, _ => (not_nonempty_emptyTwoCat ⟨a⟩).elim
    | 1, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim
    | 1, 1, 1 => (positiveGray B₁ k).interchange_comp_left (i := 0) (j := 0) (l := 0) f f' g
  interchange_comp_right {i j l a _ b _ _} f g g' := match i, j, l with
    | 0, 0, 0 => (positiveGray B₀ k).interchange_comp_right (i := 0) (j := 0) (l := 0) f g g'
    | 0, 0, 1 => (DrinfeldCenter.halfBraiding_tensor ((centralWord J₀).obj f.obj) g g').trans
      ((Category.id_comp _).trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
        (congrArg (_ ≫ ·) (Category.comp_id _)))))).symm
    | 0, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim
    | 0, 1, 1 => DrinfeldCenter.halfBraiding_of_eq_tensor_inv
      (centralWord_tensor J₁ g.obj g'.obj) f
    | 1, 0, _ => (not_nonempty_emptyTwoCat ⟨a⟩).elim
    | 1, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim
    | 1, 1, 1 => (positiveGray B₁ k).interchange_comp_right (i := 0) (j := 0) (l := 0) f g g'
  left_interchange {h i j l} c a _ b _ f g := match h, i, j, l with
    | 0, 0, 0, 0 => HEq.rfl
    | 0, 0, 0, 1 => HEq.rfl
    | 0, 0, 1, 1 => HEq.rfl
    | 0, 1, 1, 1 => forget_map_braiding_inv J₁ g.obj f.obj
    | 1, 1, 1, 1 => HEq.rfl
    | 0, 0, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim
    | 0, 1, 0, _ => (not_nonempty_emptyTwoCat ⟨a⟩).elim
    | 0, 1, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim
    | 1, 0, _, _ => (not_nonempty_emptyTwoCat ⟨c⟩).elim
    | 1, 1, 0, _ => (not_nonempty_emptyTwoCat ⟨a⟩).elim
    | 1, 1, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim
  right_interchange {i j l m} c a _ b _ f g := match i, j, l, m with
    | 0, 0, 0, 0 => HEq.rfl
    | 0, 0, 0, 1 => forget_map_braiding_inv_rev J₀ hJ₀ g.obj f.obj
    | 0, 0, 1, 1 => HEq.rfl
    | 0, 1, 1, 1 => HEq.rfl
    | 1, 1, 1, 1 => HEq.rfl
    | 0, 0, 1, 0 => (not_nonempty_emptyTwoCat ⟨c⟩).elim
    | 0, 1, 0, _ => (not_nonempty_emptyTwoCat ⟨b⟩).elim
    | 0, 1, 1, 0 => (not_nonempty_emptyTwoCat ⟨c⟩).elim
    | 1, 0, _, _ => (not_nonempty_emptyTwoCat ⟨a⟩).elim
    | 1, 1, 0, _ => (not_nonempty_emptyTwoCat ⟨b⟩).elim
    | 1, 1, 1, 0 => (not_nonempty_emptyTwoCat ⟨c⟩).elim
  middle_interchange {h i j l} c a _ b _ f g := match h, i, j, l with
    | 0, 0, 0, 0 => HEq.rfl
    | 0, 0, 0, 1 => HEq.rfl
    | 0, 0, 1, 1 => heq_of_eq (halfBraiding_centralWord J₀ J₁ hJ f.obj g.obj)
    | 0, 1, 1, 1 => HEq.rfl
    | 1, 1, 1, 1 => HEq.rfl
    | 0, 0, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim
    | 0, 1, 0, _ => (not_nonempty_emptyTwoCat ⟨c⟩).elim
    | 0, 1, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim
    | 1, 0, _, _ => (not_nonempty_emptyTwoCat ⟨a⟩).elim
    | 1, 1, 0, _ => (not_nonempty_emptyTwoCat ⟨c⟩).elim
    | 1, 1, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim

end FurtherNotions.MugerFibre
