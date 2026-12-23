/-
The linear Gray category of pairs of objects of two linear Gray categories.
-/
import Canon.HigherFusion.FusionTwo.Classification.UnitMap
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Related.Basic
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.StrictFunctors
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Values

/-!
# The linear Gray category of a relation

## Main definitions

* `GrayRelation.gray R`: the linear Gray category of pairs.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells GrayWords PairPredicates
open GrayCategories (mkTwoFun heq_functor cell_eq_iff)
open LinearTwoCat (heq_obj)

variable {k : Type w} [Field k] {ι : Type} {X Y : LinearGrayCat.{w, u} k ι} {i j l m : ι}

namespace GrayRelation

variable (R : GrayRelation X Y)

variable (i j) in
/-- The 2-category of pairs. -/
abbrev pairs : LinearTwoCat.{w, u} k := (R.core i j).toTwoCat

variable {R}

/-- The 2-morphisms of pairs that have equal ends are equal if they are equal in `X`. -/
theorem cell_ext {a b a' b' : R.pairs i j} {f g : a ⟶ b} {f' g' : a' ⟶ b'} {θ : f ⟶ g}
    {θ' : f' ⟶ g'} (ha : a = a') (hb : b = b') (hf : f ≍ f') (hg : g ≍ g')
    (h : cell (B := X.hom i j) (f := Hom.fst f) (g := Hom.fst g) θ =
      cell (B := X.hom i j) (f := Hom.fst f') (g := Hom.fst g') θ') : θ ≍ θ' := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  exact heq_of_eq (cell_injective (B := X.hom i j) h)

/-! ### Tensor products -/

variable (R) in
/-- The pair of units. -/
def unitObj (i : ι) : R.pairs i i := ⟨X.unit i, Y.unit i, R.unit i⟩

/-- The tensor product of two pairs of objects. -/
def tensorObj (a : R.pairs i j) (b : R.pairs j l) : R.pairs i l :=
  ⟨X.tensor a.fst b.fst, Y.tensor a.snd b.snd, R.tensor a b⟩

/-- The pair of units is neutral on the left. -/
theorem unit_tensorObj (a : R.pairs i j) : tensorObj (R.unitObj i) a = a :=
  Obj.ext (X.unit_tensor _) (Y.unit_tensor _)

/-- The pair of units is neutral on the right. -/
theorem tensorObj_unit (a : R.pairs i j) : tensorObj a (R.unitObj j) = a :=
  Obj.ext (X.tensor_unit _) (Y.tensor_unit _)

/-- The tensor product of pairs is associative. -/
theorem tensorObj_assoc (a : R.pairs i j) (b : R.pairs j l) (c : R.pairs l m) :
    tensorObj (tensorObj a b) c = tensorObj a (tensorObj b c) :=
  Obj.ext (X.tensor_assoc _ _ _) (Y.tensor_assoc _ _ _)

/-- The tensor product of a pair of objects and a pair of 1-morphisms. -/
def leftHom (a : R.pairs i j) {b c : R.pairs j l} (f : b ⟶ c) : tensorObj a b ⟶ tensorObj a c :=
  ⟨((X.left a.fst).map _ _).obj f.fst, ((Y.left a.snd).map _ _).obj f.snd, R.one_left a f⟩

/-- The tensor product of a pair of 1-morphisms and a pair of objects. -/
def rightHom {b c : R.pairs i j} (f : b ⟶ c) (a : R.pairs j l) : tensorObj b a ⟶ tensorObj c a :=
  ⟨((X.right a.fst).map _ _).obj f.fst, ((Y.right a.snd).map _ _).obj f.snd, R.one_right a f⟩

/-- Tensor products on the left preserve composition. -/
theorem leftHom_comp (a : R.pairs i j) {b c d : R.pairs j l} (f : b ⟶ c) (g : c ⟶ d) :
    leftHom a (f ≫ g) = leftHom a f ≫ leftHom a g :=
  Hom.ext ((X.left a.fst).map_comp _ _) ((Y.left a.snd).map_comp _ _)

/-- Tensor products on the right preserve composition. -/
theorem rightHom_comp {b c d : R.pairs i j} (f : b ⟶ c) (g : c ⟶ d) (a : R.pairs j l) :
    rightHom (f ≫ g) a = rightHom f a ≫ rightHom g a :=
  Hom.ext ((X.right a.fst).map_comp _ _) ((Y.right a.snd).map_comp _ _)

/-- The tensor product with a pair of objects on the left. -/
def leftFun (a : R.pairs i j) : LinearTwoFun (R.pairs j l) (R.pairs i l) (tensorObj a) :=
  mkTwoFun _ (fun b c =>
      { obj := leftHom a
        map := fun η => ((X.left a.fst).map b.fst c.fst).map η
        map_id := fun f => ((X.left a.fst).map b.fst c.fst).map_id f.fst
        map_comp := fun η θ => ((X.left a.fst).map b.fst c.fst).map_comp η θ })
    (fun b c => by
      obtain ⟨h, h'⟩ := (X.left (l := l) a.fst).linear b.fst c.fst
      exact ⟨⟨h.map_add⟩, ⟨h'.map_smul⟩⟩)
    (fun b => Hom.ext ((X.left a.fst).map_id b.fst) ((Y.left a.snd).map_id b.snd))
    (fun f g => leftHom_comp a f g)
    (fun f g g' θ => cell_ext rfl rfl (heq_of_eq (leftHom_comp a f g))
      (heq_of_eq (leftHom_comp a f g')) (cell_map_whiskerLeft (X.left a.fst) f.fst θ))
    (fun {_ _ _ f f'} η g => cell_ext rfl rfl (heq_of_eq (leftHom_comp a f g))
      (heq_of_eq (leftHom_comp a f' g)) (cell_map_whiskerRight (X.left a.fst) η g.fst))

/-- The tensor product with a pair of objects on the right. -/
def rightFun (a : R.pairs j l) :
    LinearTwoFun (R.pairs i j) (R.pairs i l) (fun b => tensorObj b a) :=
  mkTwoFun _ (fun b c =>
      { obj := fun f => rightHom f a
        map := fun η => ((X.right a.fst).map b.fst c.fst).map η
        map_id := fun f => ((X.right a.fst).map b.fst c.fst).map_id f.fst
        map_comp := fun η θ => ((X.right a.fst).map b.fst c.fst).map_comp η θ })
    (fun b c => by
      obtain ⟨h, h'⟩ := (X.right (i := i) a.fst).linear b.fst c.fst
      exact ⟨⟨h.map_add⟩, ⟨h'.map_smul⟩⟩)
    (fun b => Hom.ext ((X.right a.fst).map_id b.fst) ((Y.right a.snd).map_id b.snd))
    (fun f g => rightHom_comp f g a)
    (fun f g g' θ => cell_ext rfl rfl (heq_of_eq (rightHom_comp f g a))
      (heq_of_eq (rightHom_comp f g' a)) (cell_map_whiskerLeft (X.right a.fst) f.fst θ))
    (fun {_ _ _ f f'} η g => cell_ext rfl rfl (heq_of_eq (rightHom_comp f g a))
      (heq_of_eq (rightHom_comp f' g a)) (cell_map_whiskerRight (X.right a.fst) η g.fst))

/-- The first members of pairs, as a strict 2-functor. -/
def fstFun : LinearTwoFun (R.pairs i j) (X.hom i j) Obj.fst :=
  mkTwoFun _ (fun _ _ =>
      { obj := Hom.fst
        map := fun η => η
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl })
    (fun _ _ => ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => HEq.rfl)
    (fun _ _ => HEq.rfl)

/-- Functors to pairs of 1-morphisms are equal if they are so on objects and on first members. -/
theorem functor_heq {A : Type*} [Category A] {a b a' b' : R.pairs i j} {P : A ⥤ (a ⟶ b)}
    {Q : A ⥤ (a' ⟶ b')} (ha : a = a') (hb : b = b') (ho : ∀ x, P.obj x ≍ Q.obj x)
    (hm : ∀ {x y : A} (α : x ⟶ y), mapFun fstFun (cell (P.map α)) =
      mapFun fstFun (cell (Q.map α))) : P ≍ Q :=
  heq_functor ha hb fun α => cell_eq_iff.2 ⟨ha, hb, ho _, ho _, cell_ext ha hb (ho _) (ho _) (hm α)⟩

/-- A 2-morphism of pairs is determined by its first member. -/
theorem fst_injective {a b : R.pairs i j} {f g : a ⟶ b} {θ θ' : f ⟶ g}
    (h : mapFun fstFun (cell θ) = mapFun fstFun (cell θ')) : θ = θ' :=
  cell_injective (B := X.hom i j) h

/-- The interchange of pairs of 1-morphisms. -/
def interchange {a a' : R.pairs i j} {b b' : R.pairs j l} (f : a ⟶ a') (g : b ⟶ b') :
    ((rightFun b).map a a').obj f ≫ ((leftFun a').map b b').obj g ≅
      ((leftFun a).map b b').obj g ≫ ((rightFun b').map a a').obj f where
  hom := (X.interchange (Hom.fst f) (Hom.fst g)).hom
  inv := (X.interchange (Hom.fst f) (Hom.fst g)).inv
  hom_inv_id := (X.interchange (Hom.fst f) (Hom.fst g)).hom_inv_id
  inv_hom_id := (X.interchange (Hom.fst f) (Hom.fst g)).inv_hom_id

/-- The tensor product with two pairs of objects on the left. -/
theorem leftHom_leftHom (a : R.pairs i j) (b : R.pairs j l) {c d : R.pairs l m} (f : c ⟶ d) :
    leftHom a (leftHom b f) ≍ leftHom (tensorObj a b) f :=
  Hom.heq (tensorObj_assoc a b c).symm (tensorObj_assoc a b d).symm
    (heq_obj (X.tensor_assoc _ _ _).symm (X.tensor_assoc _ _ _).symm (X.left_tensor _ _ _ _) f.fst)
    (heq_obj (Y.tensor_assoc _ _ _).symm (Y.tensor_assoc _ _ _).symm (Y.left_tensor _ _ _ _) f.snd)

/-- The tensor product with two pairs of objects on the right. -/
theorem rightHom_rightHom {c d : R.pairs i j} (f : c ⟶ d) (a : R.pairs j l) (b : R.pairs l m) :
    rightHom (rightHom f a) b ≍ rightHom f (tensorObj a b) :=
  Hom.heq (tensorObj_assoc c a b) (tensorObj_assoc d a b)
    (heq_obj (X.tensor_assoc _ _ _) (X.tensor_assoc _ _ _) (X.right_tensor _ _ _ _) f.fst)
    (heq_obj (Y.tensor_assoc _ _ _) (Y.tensor_assoc _ _ _) (Y.right_tensor _ _ _ _) f.snd)

/-- The tensor product with a pair of objects on each side. -/
theorem leftHom_rightHom (a : R.pairs i j) {c d : R.pairs j l} (f : c ⟶ d) (b : R.pairs l m) :
    leftHom a (rightHom f b) ≍ rightHom (leftHom a f) b :=
  Hom.heq (tensorObj_assoc a c b).symm (tensorObj_assoc a d b).symm
    (heq_obj (X.tensor_assoc _ _ _).symm (X.tensor_assoc _ _ _).symm (X.left_right _ _ _ _) f.fst)
    (heq_obj (Y.tensor_assoc _ _ _).symm (Y.tensor_assoc _ _ _).symm (Y.left_right _ _ _ _) f.snd)

variable (R) in
/-- The linear Gray category of pairs. -/
def gray : LinearGrayCat.{w, u} k ι where
  hom := R.pairs
  unit := R.unitObj
  tensor := tensorObj
  tensor_assoc := tensorObj_assoc
  unit_tensor := unit_tensorObj
  tensor_unit := tensorObj_unit
  left := leftFun
  right := rightFun
  left_unit a b := functor_heq (unit_tensorObj a) (unit_tensorObj b)
    (fun f => Hom.heq (unit_tensorObj a) (unit_tensorObj b)
      (heq_obj (X.unit_tensor _) (X.unit_tensor _) (X.left_unit _ _) f.fst)
      (heq_obj (Y.unit_tensor _) (Y.unit_tensor _) (Y.left_unit _ _) f.snd))
    fun α => tensorLeft_unit X (cell α)
  right_unit a b := functor_heq (tensorObj_unit a) (tensorObj_unit b)
    (fun f => Hom.heq (tensorObj_unit a) (tensorObj_unit b)
      (heq_obj (X.tensor_unit _) (X.tensor_unit _) (X.right_unit _ _) f.fst)
      (heq_obj (Y.tensor_unit _) (Y.tensor_unit _) (Y.right_unit _ _) f.snd))
    fun α => tensorRight_unit X (cell α)
  left_tensor a b c d := functor_heq (tensorObj_assoc a b c).symm (tensorObj_assoc a b d).symm
    (fun f => leftHom_leftHom a b f) fun α => (tensorLeft_tensor X a.fst b.fst (cell α)).symm
  right_tensor a b c d := functor_heq (tensorObj_assoc c a b) (tensorObj_assoc d a b)
    (fun f => rightHom_rightHom f a b) fun α => (tensorRight_tensor X a.fst b.fst (cell α)).symm
  left_right a b c d := functor_heq (tensorObj_assoc a c b).symm (tensorObj_assoc a d b).symm
    (fun f => leftHom_rightHom a f b) fun α => tensorLeft_tensorRight X a.fst b.fst (cell α)
  interchange := GrayRelation.interchange
  interchange_natural_left η g := X.interchange_natural_left η g.fst
  interchange_natural_right f _ _ θ := X.interchange_natural_right f.fst θ
  interchange_comp_left f f' g := fst_injective (by
    simp only [cell_comp, cell_eqToHom, cell_associator_hom, cell_associator_inv, one_mul, mul_one,
      map_mul]
    exact (cross_comp_left X f.fst f'.fst g.fst).trans (congrArg₂ (· * ·) (left_cell _ _)
      (right_cell _ _)))
  interchange_comp_right f g g' := fst_injective (by
    simp only [cell_comp, cell_eqToHom, cell_associator_hom, cell_associator_inv, one_mul, mul_one,
      map_mul]
    exact (cross_comp_right X f.fst g.fst g'.fst).trans (congrArg₂ (· * ·) (right_cell _ _)
      (left_cell _ _)))
  left_interchange c a a' b b' f g :=
    cell_ext (tensorObj_assoc c a b).symm (tensorObj_assoc c a' b').symm
      ((heq_of_eq ((leftFun c).map_comp _ _)).trans (heq_comp (tensorObj_assoc c a b).symm
        (tensorObj_assoc c a' b).symm (tensorObj_assoc c a' b').symm (leftHom_rightHom c f b)
        (leftHom_leftHom c a' g)))
      ((heq_of_eq ((leftFun c).map_comp _ _)).trans (heq_comp (tensorObj_assoc c a b).symm
        (tensorObj_assoc c a b').symm (tensorObj_assoc c a' b').symm (leftHom_leftHom c a g)
        (leftHom_rightHom c f b')))
      (tensorLeft_cross X c.fst f.fst g.fst)
  right_interchange c a a' b b' f g :=
    cell_ext (tensorObj_assoc a b c) (tensorObj_assoc a' b' c)
      ((heq_of_eq ((rightFun c).map_comp _ _)).trans (heq_comp (tensorObj_assoc a b c)
        (tensorObj_assoc a' b c) (tensorObj_assoc a' b' c) (rightHom_rightHom f b c)
        (leftHom_rightHom a' g c).symm))
      ((heq_of_eq ((rightFun c).map_comp _ _)).trans (heq_comp (tensorObj_assoc a b c)
        (tensorObj_assoc a b' c) (tensorObj_assoc a' b' c) (leftHom_rightHom a g c).symm
        (rightHom_rightHom f b' c)))
      (tensorRight_cross X c.fst f.fst g.fst)
  middle_interchange c a a' b b' f g :=
    cell_ext (tensorObj_assoc a c b) (tensorObj_assoc a' c b')
      (heq_comp (tensorObj_assoc a c b) (tensorObj_assoc a' c b) (tensorObj_assoc a' c b')
        (rightHom_rightHom f c b) (leftHom_leftHom a' c g).symm)
      (heq_comp (tensorObj_assoc a c b) (tensorObj_assoc a c b') (tensorObj_assoc a' c b')
        (leftHom_leftHom a c g).symm (rightHom_rightHom f c b'))
      (cross_middle X c.fst f.fst g.fst)

end GrayRelation

end FurtherProofs.MultifusionClassification
