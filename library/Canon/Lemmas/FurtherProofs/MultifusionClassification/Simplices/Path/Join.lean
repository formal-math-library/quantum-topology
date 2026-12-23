/-
Strict functors to the squares between points of a linear Gray category.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Path.Functor

/-!
# Strict functors to squares

Two strict functors to a linear Gray category that agree after tensoring with the points are the two
sides of a strict functor to the squares.

## Main definitions

* `JoinedFunctors p A B`: the two functors agree after tensoring with the points.
* `joinFunctor`: the strict functor to squares.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells GrayWords PathObj
open GrayCategories (mkTwoFun functor_ext cell_eq_iff)
open UniversalMonoid (word word_comp word_eqToHom word_injective)
open CoherentSections (isEquivalence_eqToHom)
open LinearTwoCat (heq_obj)

variable {k : Type w} [Field k] {κ ι : Type} {C : LinearGrayCat.{w, u} k κ}
  {D : LinearGrayCat.{w, u} k ι} {t : ι} {g : κ → ι} {i j l : κ}

/-- Two strict functors are *joined* by the points if they agree after tensoring with them. -/
structure JoinedFunctors (p : ∀ i, D.hom i t) (A : LinearGrayCat.Functor C D g)
    (B : LinearGrayCat.Functor C D fun _ => t) : Prop where
  /-- They agree on 2-morphisms. -/
  cell_eq {i j : κ} {x y : C.hom i j} {f f' : x ⟶ y} (α : f ⟶ f') :
    GrayCategories.cell (((D.right (p (g j))).map _ _).map (((A.fn i j).map x y).map α)) =
      GrayCategories.cell (((D.left (p (g i))).map _ _).map (((B.fn i j).map x y).map α))

variable {p : ∀ i, D.hom i t} {A : LinearGrayCat.Functor C D g}
  {B : LinearGrayCat.Functor C D fun _ => t} (h : JoinedFunctors p A B)

namespace JoinedFunctors

include h

/-- The functors agree on objects. -/
theorem tensor_eq (x : C.hom i j) : D.tensor (A.obj i j x) (p (g j)) =
    D.tensor (p (g i)) (B.obj i j x) := (cell_eq_iff.1 (h.cell_eq (𝟙 (𝟙 x)))).1

/-- The functors agree on 1-morphisms. -/
theorem word_eq {x y : C.hom i j} (f : x ⟶ y) :
    word (((D.right (p (g j))).map _ _).obj (((A.fn i j).map x y).obj f)) =
      word (((D.left (p (g i))).map _ _).obj (((B.fn i j).map x y).obj f)) := by
  have e := (cell_eq_iff.1 (h.cell_eq (𝟙 f))).2.2.1
  exact UniversalMonoid.word_heq (h.tensor_eq x) (h.tensor_eq y) e

end JoinedFunctors

/-- The square of an object. -/
def joinObj (x : C.hom i j) : PathObj D p (g i) (g j) where
  fst := A.obj i j x
  snd := B.obj i j x
  arrow := eqToHom (h.tensor_eq x)
  isEquivalence := isEquivalence_eqToHom _

/-- The squares of 1-morphisms commute. -/
theorem joinHom_comm {x y : C.hom i j} (f : x ⟶ y) :
    ((D.right (p (g j))).map _ _).obj (((A.fn i j).map x y).obj f) ≫ eqToHom (h.tensor_eq y) =
      eqToHom (h.tensor_eq x) ≫ ((D.left (p (g i))).map _ _).obj (((B.fn i j).map x y).obj f) :=
  word_injective (by
    rw [word_comp, word_comp, word_eqToHom, word_eqToHom, mul_one, one_mul, h.word_eq])

/-- The 1-morphism of squares of a 1-morphism. -/
def joinHom {x y : C.hom i j} (f : x ⟶ y) : PathObj.Hom (joinObj h x) (joinObj h y) where
  fst := ((A.fn i j).map x y).obj f
  snd := ((B.fn i j).map x y).obj f
  iso := eqToIso (joinHom_comm h f)

/-- The squares of 1-morphisms are identities. -/
theorem cell_iso_joinHom {x y : C.hom i j} (f : x ⟶ y) : cell (joinHom h f).iso.hom = 1 :=
  cell_eqToHom (joinHom_comm h f)

/-- The square of an identity. -/
theorem joinHom_id (x : C.hom i j) : joinHom h (𝟙 x) = PathObj.Hom.id (joinObj h x) :=
  Hom.ext_cell ((A.fn i j).map_id x) ((B.fn i j).map_id x)
    ((cell_iso_joinHom h _).trans (Hom.cell_iso_id _).symm)

/-- The square of a composite. -/
theorem joinHom_comp {x y z : C.hom i j} (f : x ⟶ y) (f' : y ⟶ z) :
    joinHom h (f ≫ f') = (joinHom h f).comp (joinHom h f') :=
  Hom.ext_cell ((A.fn i j).map_comp f f') ((B.fn i j).map_comp f f') (by
    rw [Hom.cell_iso_comp, cell_iso_joinHom, cell_iso_joinHom, cell_iso_joinHom, map_one, map_one,
      mul_one])

/-- The square of a unit. -/
theorem joinObj_unit (i : κ) : joinObj h (C.unit i) = PathObj.unit D p (g i) :=
  ext_word (A.obj_unit i) (B.obj_unit i) (by
    simp only [joinObj, PathObj.unit, word_eqToHom])

/-- The square of a tensor product. -/
theorem joinObj_tensor (x : C.hom i j) (y : C.hom j l) :
    joinObj h (C.tensor x y) = PathObj.tensor (joinObj h x) (joinObj h y) :=
  ext_word (A.obj_tensor x y) (B.obj_tensor x y) (by
    rw [PathObj.tensor, word_paste]
    simp only [joinObj, obj_eqToHom, word_eqToHom, mul_one])

/-- Tensor products on the left. -/
theorem joinHom_left (a : C.hom i j) {x y : C.hom j l} (f : x ⟶ y) :
    joinHom h (((C.left a).map x y).obj f) ≍ Hom.left (joinObj h a) (joinHom h f) :=
  Hom.heq (joinObj_tensor h a x) (joinObj_tensor h a y)
    (heq_obj (A.obj_tensor _ _) (A.obj_tensor _ _) (A.fn_left _ _ _) f)
    (heq_obj (B.obj_tensor _ _) (B.obj_tensor _ _) (B.fn_left _ _ _) f) (by
    rw [cell_iso_joinHom, Hom.cell_iso_left, cell_iso_joinHom, map_one, map_one, one_mul]
    exact ((congrArg _ (crossInv_eqToHom D (h.tensor_eq a) _)).trans (map_one _)).symm)

/-- Tensor products on the right. -/
theorem joinHom_right {x y : C.hom i j} (f : x ⟶ y) (b : C.hom j l) :
    joinHom h (((C.right b).map x y).obj f) ≍ Hom.right (joinHom h f) (joinObj h b) :=
  Hom.heq (joinObj_tensor h x b) (joinObj_tensor h y b)
    (heq_obj (A.obj_tensor _ _) (A.obj_tensor _ _) (A.fn_right _ _ _) f)
    (heq_obj (B.obj_tensor _ _) (B.obj_tensor _ _) (B.fn_right _ _ _) f) (by
    rw [cell_iso_joinHom, Hom.cell_iso_right, cell_iso_joinHom, map_one, map_one, mul_one]
    exact ((congrArg _ (cross_eqToHom D _ (h.tensor_eq b))).trans (map_one _)).symm)

/-- The values of a 2-morphism agree on the squares. -/
theorem matches_join {x y : C.hom i j} {f f' : x ⟶ y} (α : f ⟶ f') :
    Hom.Matches (joinHom h f) (joinHom h f') (((A.fn i j).map x y).map α)
      (((B.fn i j).map x y).map α) :=
  Hom.matches_iff.2 (by
    rw [cell_iso_joinHom, cell_iso_joinHom, mul_one, one_mul]
    exact (right_eqToHom_cell (h.tensor_eq y) (((D.right (p (g j))).map _ _).map _)).trans
      ((cell_of_cell (h.cell_eq α)).trans (left_eqToHom_cell (h.tensor_eq x) _).symm))

/-- The square of an object, in the 2-category of squares. -/
def joinValue (x : C.hom i j) : squares D p (g i) (g j) := joinObj h x

/-- The strict 2-functors to squares. -/
def joinFun (i j : κ) : LinearTwoFun (C.hom i j) (squares D p (g i) (g j)) (joinValue h) :=
  mkTwoFun _ (fun x y =>
      { obj := joinHom h
        map := fun η => ((A.fn i j).map x y).map η
        map_id := fun f => ((A.fn i j).map x y).map_id f
        map_comp := fun η θ => ((A.fn i j).map x y).map_comp η θ })
    (fun x y => by
      obtain ⟨h, h'⟩ := (A.fn i j).linear x y
      exact ⟨⟨h.map_add⟩, ⟨h'.map_smul⟩⟩)
    (joinHom_id h) (joinHom_comp h)
    (fun f g g' θ => cell_ext rfl rfl (heq_of_eq (joinHom_comp h f g))
      (heq_of_eq (joinHom_comp h f g')) (cell_map_whiskerLeft (A.fn i j) f θ))
    (fun {x y z f f'} η g => cell_ext rfl rfl (heq_of_eq (joinHom_comp h f g))
      (heq_of_eq (joinHom_comp h f' g)) (cell_map_whiskerRight (A.fn i j) η g))

/-- The strict functor to squares. -/
def joinFunctor : LinearGrayCat.Functor C (pathGray D p) g where
  obj _ _ := joinValue h
  fn := joinFun h
  obj_unit := joinObj_unit h
  obj_tensor := joinObj_tensor h
  fn_left a x y := functor_heq (joinObj_tensor h a x) (joinObj_tensor h a y)
    (fun f => joinHom_left h a f) fun α => mapFun_tensorLeft A a (cell α)
  fn_right b x y := functor_heq (joinObj_tensor h x b) (joinObj_tensor h y b)
    (fun f => joinHom_right h f b) fun α => mapFun_tensorRight A b (cell α)
  fn_interchange {_ _ _ a a' b b'} f g := cell_ext (joinObj_tensor h a b) (joinObj_tensor h a' b')
    ((heq_of_eq ((joinFun h _ _).map_comp _ _)).trans (heq_comp (joinObj_tensor h a b)
      (joinObj_tensor h a' b) (joinObj_tensor h a' b') (joinHom_right h f b) (joinHom_left h a' g)))
    ((heq_of_eq ((joinFun h _ _).map_comp _ _)).trans (heq_comp (joinObj_tensor h a b)
      (joinObj_tensor h a b') (joinObj_tensor h a' b') (joinHom_left h a g) (joinHom_right h f b')))
    (mapFun_cross A f g)

end FurtherProofs.MultifusionClassification
