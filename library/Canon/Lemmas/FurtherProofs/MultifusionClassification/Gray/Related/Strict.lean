/-
Strict functors between the linear Gray categories of pairs.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.FunctorWords
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Related.Gray

/-!
# Strict functors of relations

Strict functors of both sides that carry pairs to pairs give a strict functor between the linear
Gray categories of pairs.

## Main definitions

* `GrayRelation.Map R S`: strict functors of both sides that carry pairs to pairs.
* `GrayRelation.Map.gray Φ`: the strict functor of the linear Gray categories of pairs.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells GrayWords
open GrayCategories (mkTwoFun)
open LinearTwoCat (heq_obj)

variable {k : Type w} [Field k] {ι : Type} {X Y X' Y' : LinearGrayCat.{w, u} k ι} {i j l : ι}

namespace GrayRelation

/-- Strict functors of both sides that carry pairs to pairs. -/
structure Map (R : GrayRelation X Y) (S : GrayRelation X' Y') where
  /-- The strict functor of the first sides. -/
  left : X ⟶ X'
  /-- The strict functor of the second sides. -/
  right : Y ⟶ Y'
  /-- Pairs of objects are carried to pairs of objects. -/
  obj {i j : ι} (a : R.P.Obj i j) : S.obj (left.obj i j a.fst) (right.obj i j a.snd)
  /-- Pairs of 1-morphisms are carried to pairs of 1-morphisms. -/
  one {i j : ι} {a b : R.P.Obj i j} (f : PairPredicates.Hom a b) :
    S.one (((left.fn i j).map _ _).obj f.fst) (((right.fn i j).map _ _).obj f.snd)

namespace Map

variable {R : GrayRelation X Y} {S : GrayRelation X' Y'} (Φ : Map R S)

/-- The value of a pair of objects. -/
def mapObj (a : R.pairs i j) : S.pairs i j :=
  ⟨Φ.left.obj i j a.fst, Φ.right.obj i j a.snd, Φ.obj a⟩

/-- The value of a pair of 1-morphisms. -/
def mapHom {a b : R.pairs i j} (f : a ⟶ b) : Φ.mapObj a ⟶ Φ.mapObj b :=
  ⟨((Φ.left.fn i j).map _ _).obj f.fst, ((Φ.right.fn i j).map _ _).obj f.snd, Φ.one f⟩

/-- The value of a composite. -/
theorem mapHom_comp {a b c : R.pairs i j} (f : a ⟶ b) (g : b ⟶ c) :
    Φ.mapHom (f ≫ g) = Φ.mapHom f ≫ Φ.mapHom g :=
  PairPredicates.Hom.ext ((Φ.left.fn i j).map_comp _ _) ((Φ.right.fn i j).map_comp _ _)

/-- The action on the 2-category of pairs. -/
def mapFun : LinearTwoFun (R.pairs i j) (S.pairs i j) Φ.mapObj :=
  mkTwoFun _ (fun a b =>
      { obj := Φ.mapHom
        map := fun η => ((Φ.left.fn i j).map a.fst b.fst).map η
        map_id := fun f => ((Φ.left.fn i j).map a.fst b.fst).map_id f.fst
        map_comp := fun η θ => ((Φ.left.fn i j).map a.fst b.fst).map_comp η θ })
    (fun a b => by
      obtain ⟨h, h'⟩ := (Φ.left.fn i j).linear a.fst b.fst
      exact ⟨⟨h.map_add⟩, ⟨h'.map_smul⟩⟩)
    (fun a => PairPredicates.Hom.ext ((Φ.left.fn i j).map_id a.fst)
      ((Φ.right.fn i j).map_id a.snd))
    (fun f g => Φ.mapHom_comp f g)
    (fun f g g' θ => cell_ext rfl rfl (heq_of_eq (Φ.mapHom_comp f g))
      (heq_of_eq (Φ.mapHom_comp f g')) (cell_map_whiskerLeft (Φ.left.fn i j) f.fst θ))
    (fun {_ _ _ f f'} η g => cell_ext rfl rfl (heq_of_eq (Φ.mapHom_comp f g))
      (heq_of_eq (Φ.mapHom_comp f' g)) (cell_map_whiskerRight (Φ.left.fn i j) η g.fst))

/-- The value of a tensor product of pairs of objects. -/
theorem mapObj_tensorObj (a : R.pairs i j) (b : R.pairs j l) :
    Φ.mapObj (tensorObj a b) = tensorObj (Φ.mapObj a) (Φ.mapObj b) :=
  PairPredicates.Obj.ext (Φ.left.obj_tensor _ _) (Φ.right.obj_tensor _ _)

/-- The value of a tensor product with a pair of objects on the left. -/
theorem mapHom_leftHom (a : R.pairs i j) {b c : R.pairs j l} (f : b ⟶ c) :
    Φ.mapHom (leftHom a f) ≍ leftHom (Φ.mapObj a) (Φ.mapHom f) :=
  PairPredicates.Hom.heq (Φ.mapObj_tensorObj a b) (Φ.mapObj_tensorObj a c)
    (heq_obj (Φ.left.obj_tensor _ _) (Φ.left.obj_tensor _ _) (Φ.left.fn_left _ _ _) f.fst)
    (heq_obj (Φ.right.obj_tensor _ _) (Φ.right.obj_tensor _ _) (Φ.right.fn_left _ _ _) f.snd)

/-- The value of a tensor product with a pair of objects on the right. -/
theorem mapHom_rightHom {b c : R.pairs i j} (f : b ⟶ c) (a : R.pairs j l) :
    Φ.mapHom (rightHom f a) ≍ rightHom (Φ.mapHom f) (Φ.mapObj a) :=
  PairPredicates.Hom.heq (Φ.mapObj_tensorObj b a) (Φ.mapObj_tensorObj c a)
    (heq_obj (Φ.left.obj_tensor _ _) (Φ.left.obj_tensor _ _) (Φ.left.fn_right _ _ _) f.fst)
    (heq_obj (Φ.right.obj_tensor _ _) (Φ.right.obj_tensor _ _) (Φ.right.fn_right _ _ _) f.snd)

/-- The strict functor of the linear Gray categories of pairs. -/
def gray : R.gray ⟶ S.gray where
  obj _ _ := Φ.mapObj
  fn _ _ := Φ.mapFun
  obj_unit _ := PairPredicates.Obj.ext (Φ.left.obj_unit _) (Φ.right.obj_unit _)
  obj_tensor a b := Φ.mapObj_tensorObj a b
  fn_left a b c := functor_heq (Φ.mapObj_tensorObj a b) (Φ.mapObj_tensorObj a c)
    (fun f => Φ.mapHom_leftHom a f) fun α => mapFun_tensorLeft Φ.left a.fst (cell α)
  fn_right a b c := functor_heq (Φ.mapObj_tensorObj b a) (Φ.mapObj_tensorObj c a)
    (fun f => Φ.mapHom_rightHom f a) fun α => mapFun_tensorRight Φ.left a.fst (cell α)
  fn_interchange {_ _ _ a a' b b'} f g := cell_ext (Φ.mapObj_tensorObj a b)
    (Φ.mapObj_tensorObj a' b')
    ((heq_of_eq (Φ.mapFun.map_comp _ _)).trans (heq_comp (Φ.mapObj_tensorObj a b)
      (Φ.mapObj_tensorObj a' b) (Φ.mapObj_tensorObj a' b') (Φ.mapHom_rightHom f b)
      (Φ.mapHom_leftHom a' g)))
    ((heq_of_eq (Φ.mapFun.map_comp _ _)).trans (heq_comp (Φ.mapObj_tensorObj a b)
      (Φ.mapObj_tensorObj a b') (Φ.mapObj_tensorObj a' b') (Φ.mapHom_leftHom a g)
      (Φ.mapHom_rightHom f b')))
    (mapFun_cross Φ.left f.fst g.fst)

end Map

end GrayRelation

end FurtherProofs.MultifusionClassification
