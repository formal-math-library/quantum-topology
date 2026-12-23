/-
Strict functors of linear Gray categories from products of 1- and 2-morphisms.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Products

/-!
# Strict functors and products of 1- and 2-morphisms

A strict functor of linear Gray categories preserves the products `f ⊠ g` of 1- and 2-morphisms and
their comparison with composition, and every family of strict 2-functors that does so is a strict
functor.

* `FurtherProofs.GrayCategories.GrayBox.Hom`: strict functors in terms of products.
* `FurtherProofs.GrayCategories.GrayBox.Hom.toFunctor`: the functor of linear Gray categories.
* `FurtherProofs.GrayCategories.boxHom`: a functor of linear Gray categories preserves products.
* `FurtherProofs.GrayCategories.functorOfBox`: a functor out of a linear Gray category.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k] {ι ι' : Type}

/-- A strict functor between linear Gray categories given by products: strict 2-functors that
preserve units, products and their comparison. -/
structure GrayBox.Hom (D : GrayBox.{w, u} k ι) (E : GrayBox.{w, u} k ι') (f : ι → ι') where
  /-- The map of objects of the 2-categories of morphisms. -/
  obj (i j : ι) : D.hom i j → E.hom (f i) (f j)
  /-- The 2-functors. -/
  fn (i j : ι) : LinearTwoFun (D.hom i j) (E.hom (f i) (f j)) (obj i j)
  /-- Units are preserved. -/
  obj_unit (i : ι) : obj i i (D.unit i) = E.unit (f i)
  /-- Products are preserved. -/
  map {i j l : ι} {x x' : D.hom i j} {y y' : D.hom j l} {p p' : x ⟶ x'} {q q' : y ⟶ y'}
    (α : p ⟶ p') (β : q ⟶ q') : cell (((fn i l).map _ _).map (D.map α β)) =
      cell (E.map (((fn i j).map x x').map α) (((fn j l).map y y').map β))
  /-- The comparison is preserved. -/
  comp {i j l : ι} {x x' x'' : D.hom i j} {y y' y'' : D.hom j l} (p : x ⟶ x') (q : y ⟶ y')
    (p' : x' ⟶ x'') (q' : y' ⟶ y'') : cell (((fn i l).map _ _).map (D.comp p q p' q').hom) =
      cell (E.comp (((fn i j).map x x').obj p) (((fn j l).map y y').obj q)
        (((fn i j).map x' x'').obj p') (((fn j l).map y' y'').obj q')).hom

namespace GrayBox.Hom

variable {D : GrayBox.{w, u} k ι} {E : GrayBox.{w, u} k ι'} {f : ι → ι'} (Φ : GrayBox.Hom D E f)
  {i j l : ι}

/-- Products of objects are preserved. -/
theorem obj_tensor (a : D.hom i j) (b : D.hom j l) :
    Φ.obj i l (D.tensor a b) = E.tensor (Φ.obj i j a) (Φ.obj j l b) :=
  (cell_eq_iff.1 (Φ.map (𝟙 (𝟙 a)) (𝟙 (𝟙 b)))).1

/-- The identity of an object is preserved. -/
theorem cell_id_id (a : D.hom i j) :
    cell (((Φ.fn i j).map a a).map (𝟙 (𝟙 a))) = cell (𝟙 (𝟙 (Φ.obj i j a))) := by
  rw [CategoryTheory.Functor.map_id, (Φ.fn i j).map_id]

/-- Products of 1-morphisms are preserved. -/
theorem arr_box {a a' : D.hom i j} {b b' : D.hom j l} (p : a ⟶ a') (q : b ⟶ b') :
    arr (((Φ.fn i l).map _ _).obj (D.box p q)) =
      arr (E.box (((Φ.fn i j).map _ _).obj p) (((Φ.fn j l).map _ _).obj q)) := by
  have h := Φ.map (𝟙 p) (𝟙 q)
  rw [D.map_id] at h
  simpa only [CategoryTheory.Functor.map_id, E.map_id] using h

/-- Interchanges are preserved. -/
theorem cell_fn_interchange {a a' : D.hom i j} {b b' : D.hom j l} (p : a ⟶ a') (q : b ⟶ b') :
    cell (((Φ.fn i l).map _ _).map (D.interchange p q).hom) =
      cell (E.interchange (((Φ.fn i j).map a a').obj p) (((Φ.fn j l).map b b').obj q)).hom := by
  have h := cell_inv (e := ((Φ.fn i l).map _ _).mapIso (D.comp (𝟙 a) q p (𝟙 b')))
    (Φ.comp (𝟙 a) q p (𝟙 b'))
  rw [cell_map_congr _ (D.cell_interchange p q), E.cell_interchange]
  exact h.trans (E.inv_congr ((Φ.fn i j).map_id a) rfl rfl ((Φ.fn j l).map_id b'))

/-- The strict functor of linear Gray categories. -/
def toFunctor : LinearGrayCat.Functor D.toGrayCat E.toGrayCat f where
  obj := Φ.obj
  fn := Φ.fn
  obj_unit := Φ.obj_unit
  obj_tensor := Φ.obj_tensor
  fn_left a x y := heq_functor (Φ.obj_tensor a x) (Φ.obj_tensor a y) fun α =>
    (Φ.map _ α).trans (E.map_congr (Φ.cell_id_id a) rfl)
  fn_right b x y := heq_functor (Φ.obj_tensor x b) (Φ.obj_tensor y b) fun α =>
    (Φ.map α _).trans (E.map_congr rfl (Φ.cell_id_id b))
  fn_interchange p q := (cell_eq_iff.1 (Φ.cell_fn_interchange p q)).2.2.2.2

end GrayBox.Hom

variable {D : LinearGrayCat.{w, u} k ι} {f : ι → ι'} {i j l : ι}

section Gray

variable {E : LinearGrayCat.{w, u} k ι'} (Φ : LinearGrayCat.Functor D E f)

/-- A strict functor preserves products with an object on the left. -/
theorem cell_fn_left (a : D.hom i j) {x y : D.hom j l} {p q : x ⟶ y} (α : p ⟶ q) :
    cell (((Φ.fn i l).map _ _).map (((D.left a).map x y).map α)) =
      cell (((E.left (Φ.obj i j a)).map _ _).map (((Φ.fn j l).map x y).map α)) :=
  cell_functor (Φ.obj_tensor a x) (Φ.obj_tensor a y) (Φ.fn_left a x y) α

/-- A strict functor preserves products with an object on the right. -/
theorem cell_fn_right (b : D.hom j l) {x y : D.hom i j} {p q : x ⟶ y} (α : p ⟶ q) :
    cell (((Φ.fn i l).map _ _).map (((D.right b).map x y).map α)) =
      cell (((E.right (Φ.obj j l b)).map _ _).map (((Φ.fn i j).map x y).map α)) :=
  cell_functor (Φ.obj_tensor x b) (Φ.obj_tensor y b) (Φ.fn_right b x y) α

/-- A strict functor preserves composites of 1-morphisms. -/
theorem arr_map_comp {P Q : LinearTwoCat.{w, u} k} {F : P → Q} (Ψ : LinearTwoFun P Q F)
    {x y z : P} (p : x ⟶ y) (q : y ⟶ z) :
    arr ((Ψ.map x z).obj (p ≫ q)) = arr ((Ψ.map x y).obj p) * arr ((Ψ.map y z).obj q) := by
  rw [Ψ.map_comp, arr_comp]

/-- A strict functor preserves interchanges. -/
theorem cell_fn_interchange {a a' : D.hom i j} {b b' : D.hom j l} (p : a ⟶ a') (q : b ⟶ b') :
    cell (((Φ.fn i l).map _ _).map (D.interchange p q).hom) =
      cell (E.interchange (((Φ.fn i j).map a a').obj p) (((Φ.fn j l).map b b').obj q)).hom := by
  have hl {a : D.hom i j} {x y : D.hom j l} (p : x ⟶ y) := cell_fn_left Φ a (𝟙 p)
  have hr {b : D.hom j l} {x y : D.hom i j} (p : x ⟶ y) := cell_fn_right Φ b (𝟙 p)
  simp only [CategoryTheory.Functor.map_id] at hl hr
  refine cell_eq_iff.2 ⟨Φ.obj_tensor a b, Φ.obj_tensor a' b', ?_, ?_, Φ.fn_interchange p q⟩
  · refine (cell_eq_iff.1 (?_ : arr _ = arr _)).2.2.1
    rw [arr_map_comp, arr_comp, arr, arr, hl, hr]
  · refine (cell_eq_iff.1 (?_ : arr _ = arr _)).2.2.1
    rw [arr_map_comp, arr_comp, arr, arr, hl, hr]

/-- A strict functor preserves products of 2-morphisms. -/
theorem cell_fn_boxMap {x x' : D.hom i j} {y y' : D.hom j l} {p p' : x ⟶ x'} {q q' : y ⟶ y'}
    (α : p ⟶ p') (β : q ⟶ q') : cell (((Φ.fn i l).map _ _).map (boxMap D α β)) =
      cell (boxMap E (((Φ.fn i j).map x x').map α) (((Φ.fn j l).map y y').map β)) := by
  rw [cell_boxMap, ← cell_fn_right, ← cell_fn_left]
  exact cell_map_horiz (Φ.fn i l) _ _

/-- A strict functor preserves the comparison of products with composition. -/
theorem cell_fn_boxComp {x x' x'' : D.hom i j} {y y' y'' : D.hom j l} (p : x ⟶ x') (q : y ⟶ y')
    (p' : x' ⟶ x'') (q' : y' ⟶ y'') :
    cell (((Φ.fn i l).map _ _).map (boxComp D p q p' q').hom) =
      cell (boxComp E (((Φ.fn i j).map x x').obj p) (((Φ.fn j l).map y y').obj q)
        (((Φ.fn i j).map x' x'').obj p') (((Φ.fn j l).map y' y'').obj q')).hom := by
  have h := cell_inv (e := ((Φ.fn i l).map _ _).mapIso (D.interchange p' q))
    (cell_fn_interchange Φ p' q)
  have hl := cell_fn_left Φ x'' (𝟙 q')
  have hr := cell_fn_right Φ y (𝟙 p)
  rw [CategoryTheory.Functor.mapIso_inv] at h
  simp only [CategoryTheory.Functor.map_id, cell_id] at hl hr
  rw [cell_map_triple (Φ.fn i l) (cell_boxComp D p q p' q'), CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, cell_id, cell_id, hl, hr, h, cell_boxComp]

/-- A strict functor preserves products and their comparison. -/
def boxHom : GrayBox.Hom (toBox D) (toBox E) f where
  obj := Φ.obj
  fn := Φ.fn
  obj_unit := Φ.obj_unit
  map α β := cell_fn_boxMap Φ α β
  comp p q p' q' := cell_fn_boxComp Φ p q p' q'

end Gray

section Box

/-- The product with the identity of an object on the left. -/
theorem cell_id_boxMap (a : D.hom i j) {x y : D.hom j l} {p q : x ⟶ y} (α : p ⟶ q) :
    cell (boxMap D (𝟙 (𝟙 a)) α) = cell (((D.left a).map x y).map α) := by
  rw [cell_boxMap, CategoryTheory.Functor.map_id, cell_id, arr_right_id, arr_id_horiz]

/-- The product with the identity of an object on the right. -/
theorem cell_boxMap_id (b : D.hom j l) {x y : D.hom i j} {p q : x ⟶ y} (α : p ⟶ q) :
    cell (boxMap D α (𝟙 (𝟙 b))) = cell (((D.right b).map x y).map α) := by
  rw [cell_boxMap, CategoryTheory.Functor.map_id, cell_id, arr_left_id, horiz_arr_id]

/-- The interchange is a comparison of products. -/
theorem cell_boxComp_interchange {a a' : D.hom i j} {b b' : D.hom j l} (p : a ⟶ a') (q : b ⟶ b') :
    cell (D.interchange p q).hom = cell (boxComp D (𝟙 a) q p (𝟙 b')).inv := by
  have h := cell_boxComp D (𝟙 a) q p (𝟙 b')
  rw [arr_right_id, arr_left_id, horiz_arr_id, arr_id_horiz] at h
  exact (cell_inv (e' := (D.interchange p q).symm) h).symm

variable {E : GrayBox.{w, u} k ι'} (Φ : GrayBox.Hom (toBox D) E f)

/-- A strict functor from the products of a linear Gray category. -/
def functorOfBox : LinearGrayCat.Functor D E.toGrayCat f where
  obj := Φ.obj
  fn := Φ.fn
  obj_unit := Φ.obj_unit
  obj_tensor := Φ.obj_tensor
  fn_left {i j l} a x y := heq_functor (Φ.obj_tensor a x) (Φ.obj_tensor a y) fun α =>
    (cell_map_congr (Φ.fn i l) (cell_id_boxMap a α).symm).trans
      ((Φ.map (𝟙 (𝟙 a)) α).trans (E.map_congr (Φ.cell_id_id a) rfl))
  fn_right {i j l} b x y := heq_functor (Φ.obj_tensor x b) (Φ.obj_tensor y b) fun α =>
    (cell_map_congr (Φ.fn i l) (cell_boxMap_id b α).symm).trans
      ((Φ.map α (𝟙 (𝟙 b))).trans (E.map_congr rfl (Φ.cell_id_id b)))
  fn_interchange {i j l a a' b b'} p q := by
    refine (cell_eq_iff.1 (Eq.trans ?_ (Φ.cell_fn_interchange p q))).2.2.2.2
    exact cell_map_congr (Φ.fn i l) ((cell_boxComp_interchange p q).trans
      ((toBox D).cell_interchange p q).symm)

end Box

end FurtherProofs.GrayCategories
