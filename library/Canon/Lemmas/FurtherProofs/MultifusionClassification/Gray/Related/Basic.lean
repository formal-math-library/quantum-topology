/-
Pairs of objects and morphisms of two linear Gray categories.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.TwoCatCore
import Canon.Lemmas.FurtherProofs.UniversalMonoid.Cells

/-!
# Relations between linear Gray categories

A relation between two linear Gray categories `X` and `Y` consists of pairs of objects, of
1-morphisms and of 2-morphisms of `X` and `Y`.  They are closed under all operations, and the first
member of a pair of 2-morphisms determines the second.

## Main definitions

* `GrayRelation X Y`: relations between `X` and `Y`.
* `GrayRelation.core R i j`: the 2-category of pairs.  Its 2-morphisms are those of `X`.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells
open GrayCategories (TwoCatCore)

variable {k : Type w} [Field k] {ι : Type}

/-- Pairs of objects, of 1-morphisms and of 2-morphisms of two linear Gray categories. -/
structure PairPredicates (X Y : LinearGrayCat.{w, u} k ι) where
  /-- The pairs of objects. -/
  obj {i j : ι} (x : X.hom i j) (y : Y.hom i j) : Prop
  /-- The pairs of 1-morphisms. -/
  one {i j : ι} {x x' : X.hom i j} {y y' : Y.hom i j} (f : x ⟶ x') (g : y ⟶ y') : Prop
  /-- The pairs of 2-morphisms. -/
  two {i j : ι} {x x' : X.hom i j} {y y' : Y.hom i j} {f f' : x ⟶ x'} {g g' : y ⟶ y'}
    (θ : f ⟶ f') (κ : g ⟶ g') : Prop

namespace PairPredicates

variable {X Y : LinearGrayCat.{w, u} k ι} (P : PairPredicates X Y)

/-- A pair of objects. -/
@[ext]
structure Obj (i j : ι) where
  /-- The object of the first linear Gray category. -/
  fst : X.hom i j
  /-- The object of the second linear Gray category. -/
  snd : Y.hom i j
  /-- They belong together. -/
  mem : P.obj fst snd

variable {P}

/-- A pair of 1-morphisms. -/
@[ext]
structure Hom {i j : ι} (a b : P.Obj i j) where
  /-- The 1-morphism of the first linear Gray category. -/
  fst : a.fst ⟶ b.fst
  /-- The 1-morphism of the second linear Gray category. -/
  snd : a.snd ⟶ b.snd
  /-- They belong together. -/
  mem : P.one fst snd

variable {i j : ι}

/-- Pairs of 1-morphisms between equal pairs of objects are equal if their members are. -/
theorem Hom.heq {a b a' b' : P.Obj i j} (ha : a = a') (hb : b = b') {f : Hom a b} {g : Hom a' b'}
    (h₁ : f.fst ≍ g.fst) (h₂ : f.snd ≍ g.snd) : f ≍ g := by
  subst ha hb
  exact heq_of_eq (Hom.ext (eq_of_heq h₁) (eq_of_heq h₂))

/-- The 2-morphisms are those of the first members. -/
instance (a b : P.Obj i j) : Category.{u} (Hom a b) where
  Hom f g := f.fst ⟶ g.fst
  id f := 𝟙 f.fst
  comp η θ := η ≫ θ
  id_comp η := Category.id_comp (X := _) η
  comp_id η := Category.comp_id η
  assoc η θ κ := Category.assoc η θ κ

instance (a b : P.Obj i j) : Preadditive (Hom a b) where
  homGroup f g := inferInstanceAs (AddCommGroup (f.fst ⟶ g.fst))
  add_comp f g h := Preadditive.add_comp f.fst g.fst h.fst
  comp_add f g h := Preadditive.comp_add f.fst g.fst h.fst

instance (a b : P.Obj i j) : Linear k (Hom a b) where
  homModule f g := inferInstanceAs (Module k (f.fst ⟶ g.fst))
  smul_comp f g h := Linear.smul_comp f.fst g.fst h.fst
  comp_smul f g h := Linear.comp_smul f.fst g.fst h.fst

end PairPredicates

open PairPredicates

/-- A relation between two linear Gray categories: pairs that are closed under all operations, in
which a 2-morphism of the first determines that of the second. -/
structure GrayRelation (X Y : LinearGrayCat.{w, u} k ι) extends P : PairPredicates X Y where
  /-- Units belong together. -/
  unit (i : ι) : obj (X.unit i) (Y.unit i)
  /-- Pairs of objects are closed under tensor products. -/
  tensor {i j l : ι} (a : P.Obj i j) (b : P.Obj j l) :
    obj (X.tensor a.fst b.fst) (Y.tensor a.snd b.snd)
  /-- Identities of objects that belong together do so. -/
  one_id {i j : ι} (a : P.Obj i j) : one (𝟙 a.fst) (𝟙 a.snd)
  /-- Pairs of 1-morphisms are closed under composition. -/
  one_comp {i j : ι} {a b c : P.Obj i j} (f : Hom a b) (g : Hom b c) :
    one (f.fst ≫ g.fst) (f.snd ≫ g.snd)
  /-- Pairs of 1-morphisms are closed under tensor products with pairs of objects on the left. -/
  one_left {i j l : ι} (a : P.Obj i j) {b c : P.Obj j l} (f : Hom b c) :
    one (((X.left a.fst).map _ _).obj f.fst) (((Y.left a.snd).map _ _).obj f.snd)
  /-- Pairs of 1-morphisms are closed under tensor products with pairs of objects on the right. -/
  one_right {i j l : ι} (a : P.Obj j l) {b c : P.Obj i j} (f : Hom b c) :
    one (((X.right a.fst).map _ _).obj f.fst) (((Y.right a.snd).map _ _).obj f.snd)
  /-- Every 2-morphism of the first linear Gray category belongs to one of the second. -/
  exists_two {i j : ι} {a b : P.Obj i j} (f g : Hom a b) (θ : f.fst ⟶ g.fst) :
    ∃ κ : f.snd ⟶ g.snd, two θ κ
  /-- It belongs to only one. -/
  eq_of_two {i j : ι} {a b : P.Obj i j} {f g : Hom a b} {θ : f.fst ⟶ g.fst}
    {κ κ' : f.snd ⟶ g.snd} (h : two θ κ) (h' : two θ κ') : κ = κ'
  /-- Pairs of 2-morphisms are closed under addition. -/
  two_add {i j : ι} {a b : P.Obj i j} {f g : Hom a b} {θ θ' : f.fst ⟶ g.fst}
    {κ κ' : f.snd ⟶ g.snd} (h : two θ κ) (h' : two θ' κ') : two (θ + θ') (κ + κ')
  /-- Pairs of 2-morphisms are closed under multiplication by scalars. -/
  two_smul {i j : ι} {a b : P.Obj i j} {f g : Hom a b} (c : k) {θ : f.fst ⟶ g.fst}
    {κ : f.snd ⟶ g.snd} (h : two θ κ) : two (c • θ) (c • κ)
  /-- Identities of 1-morphisms that belong together do so. -/
  two_id {i j : ι} {a b : P.Obj i j} (f : Hom a b) : two (𝟙 f.fst) (𝟙 f.snd)
  /-- Pairs of 2-morphisms are closed under composition. -/
  two_comp {i j : ι} {a b : P.Obj i j} {f g h : Hom a b} {θ : f.fst ⟶ g.fst} {κ : f.snd ⟶ g.snd}
    {θ' : g.fst ⟶ h.fst} {κ' : g.snd ⟶ h.snd} (h : two θ κ) (h' : two θ' κ') :
    two (θ ≫ θ') (κ ≫ κ')
  /-- Pairs of 2-morphisms are closed under whiskering on the left. -/
  two_whiskerLeft {i j : ι} {a b c : P.Obj i j} (f : Hom a b) {g g' : Hom b c}
    {θ : g.fst ⟶ g'.fst} {κ : g.snd ⟶ g'.snd} (h : two θ κ) : two (f.fst ◁ θ) (f.snd ◁ κ)
  /-- Pairs of 2-morphisms are closed under whiskering on the right. -/
  two_whiskerRight {i j : ι} {a b c : P.Obj i j} {f f' : Hom a b} {θ : f.fst ⟶ f'.fst}
    {κ : f.snd ⟶ f'.snd} (h : two θ κ) (g : Hom b c) : two (θ ▷ g.fst) (κ ▷ g.snd)
  /-- Pairs of 2-morphisms are closed under tensor products with pairs of objects on the left. -/
  two_left {i j l : ι} (a : P.Obj i j) {b c : P.Obj j l} {f g : Hom b c} {θ : f.fst ⟶ g.fst}
    {κ : f.snd ⟶ g.snd} (h : two θ κ) :
    two (((X.left a.fst).map _ _).map θ) (((Y.left a.snd).map _ _).map κ)
  /-- Pairs of 2-morphisms are closed under tensor products with pairs of objects on the right. -/
  two_right {i j l : ι} (a : P.Obj j l) {b c : P.Obj i j} {f g : Hom b c} {θ : f.fst ⟶ g.fst}
    {κ : f.snd ⟶ g.snd} (h : two θ κ) :
    two (((X.right a.fst).map _ _).map θ) (((Y.right a.snd).map _ _).map κ)
  /-- Interchanges of pairs of 1-morphisms belong together. -/
  two_interchange {i j l : ι} {a a' : P.Obj i j} {b b' : P.Obj j l} (f : Hom a a') (g : Hom b b') :
    two (X.interchange f.fst g.fst).hom (Y.interchange f.snd g.snd).hom

namespace GrayRelation

variable {X Y : LinearGrayCat.{w, u} k ι} (R : GrayRelation X Y) {i j : ι}

/-- The identity of a pair of objects. -/
def idHom (a : R.P.Obj i j) : Hom a a := ⟨𝟙 a.fst, 𝟙 a.snd, R.one_id a⟩

/-- The composite of two pairs of 1-morphisms. -/
def compHom {a b c : R.P.Obj i j} (f : Hom a b) (g : Hom b c) : Hom a c :=
  ⟨f.fst ≫ g.fst, f.snd ≫ g.snd, R.one_comp f g⟩

variable (i j) in
/-- The 2-category of pairs. -/
def core : TwoCatCore.{w, u} k where
  Obj := R.P.Obj i j
  Hom := Hom
  homFinite a b := ⟨fun f g =>
    (LocallyLinear.homFinite (k := k) a.fst b.fst).finiteDimensional_hom f.fst g.fst⟩
  one := R.idHom
  mul := R.compHom
  one_mul _ := Hom.ext (Bicategory.Strict.id_comp _) (Bicategory.Strict.id_comp _)
  mul_one _ := Hom.ext (Bicategory.Strict.comp_id _) (Bicategory.Strict.comp_id _)
  mul_assoc _ _ _ := Hom.ext (Bicategory.Strict.assoc _ _ _) (Bicategory.Strict.assoc _ _ _)
  left f _ _ κ := f.fst ◁ κ
  right θ g := θ ▷ g.fst
  left_id f g := whiskerLeft_id f.fst g.fst
  left_comp f _ _ _ κ κ' := whiskerLeft_comp f.fst κ κ'
  right_id f g := id_whiskerRight f.fst g.fst
  right_comp θ θ' g := comp_whiskerRight θ θ' g.fst
  left_add f _ _ κ κ' := LocallyLinear.whiskerLeft_add (k := k) f.fst κ κ'
  left_smul f _ _ c κ := LocallyLinear.whiskerLeft_smul f.fst c κ
  right_add θ θ' g := LocallyLinear.add_whiskerRight (k := k) θ θ' g.fst
  right_smul c θ g := LocallyLinear.smul_whiskerRight c θ g.fst
  exchange θ κ := whisker_exchange θ κ
  one_left θ := heq_of_cell rfl rfl (heq_of_eq (Bicategory.Strict.id_comp _))
    (heq_of_eq (Bicategory.Strict.id_comp _)) (cell_id_whiskerLeft (B := X.hom i j) θ)
  right_one θ := heq_of_cell rfl rfl (heq_of_eq (Bicategory.Strict.comp_id _))
    (heq_of_eq (Bicategory.Strict.comp_id _)) (cell_whiskerRight_id (B := X.hom i j) θ)
  mul_left f g _ _ κ := heq_of_cell rfl rfl (heq_of_eq (Bicategory.Strict.assoc _ _ _))
    (heq_of_eq (Bicategory.Strict.assoc _ _ _)) (cell_comp_whiskerLeft f.fst g.fst κ)
  right_mul θ g h := heq_of_cell rfl rfl (heq_of_eq (Bicategory.Strict.assoc _ _ _).symm)
    (heq_of_eq (Bicategory.Strict.assoc _ _ _).symm) (cell_whiskerRight_comp θ g.fst h.fst)
  left_right f _ _ κ h := heq_of_cell rfl rfl (heq_of_eq (Bicategory.Strict.assoc _ _ _))
    (heq_of_eq (Bicategory.Strict.assoc _ _ _)) (cell_whisker_assoc f.fst κ h.fst)

end GrayRelation

end FurtherProofs.MultifusionClassification
