/-
The collage of a strict functor of linear Gray categories.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Functors
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# The collage of a strict functor

The collage of a strict functor `Φ : X ⟶ Y` of linear Gray categories on the objects `ι` has the
objects of `X` and those of `Y`.  Its morphisms to an object of `Y` are those of `Y`, also from the
objects of `X`, on which they are composed through `Φ`; its morphisms between objects of `X` are
those of `X`, and there are none from an object of `Y` to one of `X`.

## Main definitions

* `FurtherProofs.GrayCategories.collage`: the collage, on the objects `ι × Bool`.
* `FurtherProofs.GrayCategories.collageProj`: its strict functor to `Y`.
* `FurtherProofs.GrayCategories.collageMap`: the functor of collages of a factorisation.
-/

universe w u

open CategoryTheory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k]

/-! ### Tensor products of linear 2-categories -/

/-- The data of a tensor product of objects of two linear 2-categories in a third one: a strict
2-functor in each variable, with interchange isomorphisms. -/
structure Pairing (A B C : LinearTwoCat.{w, u} k) where
  /-- The tensor product of objects. -/
  obj : A → B → C
  /-- Tensoring on the left. -/
  left (a : A) : LinearTwoFun B C (obj a)
  /-- Tensoring on the right. -/
  right (b : B) : LinearTwoFun A C (obj · b)
  /-- The interchange. -/
  interchange {a a' : A} {b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    ((right b).map a a').obj f ≫ ((left a').map b b').obj g ≅
      ((left a).map b b').obj g ≫ ((right b').map a a').obj f

/-- The tensor product of a linear Gray category. -/
def pairing {ι : Type} (D : LinearGrayCat.{w, u} k ι) (i j l : ι) :
    Pairing (D.hom i j) (D.hom j l) (D.hom i l) where
  obj := D.tensor
  left := D.left
  right := D.right
  interchange := D.interchange

/-- The restriction of a tensor product along a strict 2-functor. -/
def Pairing.comap {A A' B C : LinearTwoCat.{w, u} k} (P : Pairing A B C) {f : A' → A}
    (F : LinearTwoFun A' A f) : Pairing A' B C where
  obj a := P.obj (f a)
  left a := P.left (f a)
  right b := F.comp (P.right b)
  interchange {a a' _ _} p q := P.interchange ((F.map a a').obj p) q

variable (k) in
/-- The linear 2-category without objects. -/
def emptyTwoCat : LinearTwoCat.{w, u} k :=
  let _ (a b : LocallyDiscrete (Discrete PEmpty.{u + 1})) : Preadditive (a ⟶ b) := a.as.as.elim
  let _ (a b : LocallyDiscrete (Discrete PEmpty.{u + 1})) : Linear k (a ⟶ b) := a.as.as.elim
  { Obj := LocallyDiscrete (Discrete PEmpty.{u + 1})
    locallyLinear := ⟨fun a => a.as.as.elim, fun {a} => a.as.as.elim, fun {a} => a.as.as.elim,
      fun {a} => a.as.as.elim, fun {a} => a.as.as.elim⟩ }

/-- The map from no objects. -/
def ofEmpty {T : Type u} (a : emptyTwoCat.{w, u} k) : T := nomatch a

/-- The 2-functor out of a 2-category without objects. -/
def fromEmpty {B : LinearTwoCat.{w, u} k} (f : emptyTwoCat k → B) :
    LinearTwoFun (emptyTwoCat k) B f where
  map := nofun
  linear := nofun
  map_id := nofun
  map_comp {x} := nomatch x
  map_whiskerLeft {x} := nomatch x
  map_whiskerRight {x} := nomatch x

/-- The tensor product with no objects on the left. -/
def pairingEmptyLeft (B C : LinearTwoCat.{w, u} k) : Pairing (emptyTwoCat k) B C where
  obj := nofun
  left := nofun
  right _ := fromEmpty _
  interchange {a} := nomatch a

/-- The tensor product with no objects on the right. -/
def pairingEmptyRight (A C : LinearTwoCat.{w, u} k) : Pairing A (emptyTwoCat k) C where
  obj _ := nofun
  left _ := fromEmpty _
  right := nofun
  interchange {_ _ b} := nomatch b

/-! ### The collage -/

variable {ι : Type} (X Y : LinearGrayCat.{w, u} k ι)

/-- The 2-categories of morphisms. -/
def collageHom (i j : ι × Bool) : LinearTwoCat.{w, u} k :=
  match j.2, i.2 with
  | true, _ => Y.hom i.1 j.1
  | false, false => X.hom i.1 j.1
  | false, true => emptyTwoCat k

/-- The units. -/
def collageUnit (i : ι × Bool) : collageHom X Y i i :=
  match (motive := ∀ b, collageHom X Y (i.1, b) (i.1, b)) i.2 with
  | true => Y.unit i.1
  | false => X.unit i.1

variable {X Y} (Φ : X ⟶ Y)

/-- The values in `Y` of the objects. -/
def collageObj (i j : ι × Bool) : collageHom X Y i j → Y.hom i.1 j.1 :=
  match (motive := ∀ c b, collageHom X Y (i.1, b) (j.1, c) → Y.hom i.1 j.1) j.2, i.2 with
  | true, _ => id
  | false, false => Φ.obj i.1 j.1
  | false, true => ofEmpty

/-- The 2-functors to `Y`. -/
def collageFun (i j : ι × Bool) :
    LinearTwoFun (collageHom X Y i j) (Y.hom i.1 j.1) (collageObj Φ i j) :=
  match (motive := ∀ c b, LinearTwoFun (collageHom X Y (i.1, b) (j.1, c)) (Y.hom i.1 j.1)
    (collageObj Φ (i.1, b) (j.1, c))) j.2, i.2 with
  | true, _ => LinearTwoFun.id _
  | false, false => Φ.fn i.1 j.1
  | false, true => fromEmpty _

/-- The tensor products. -/
def collagePairing (i j l : ι × Bool) :
    Pairing (collageHom X Y i j) (collageHom X Y j l) (collageHom X Y i l) :=
  match (motive := ∀ d c b, Pairing (collageHom X Y (i.1, b) (j.1, c))
    (collageHom X Y (j.1, c) (l.1, d)) (collageHom X Y (i.1, b) (l.1, d))) l.2, j.2, i.2 with
  | true, c, b => (pairing Y i.1 j.1 l.1).comap (collageFun Φ (i.1, b) (j.1, c))
  | false, false, false => pairing X i.1 j.1 l.1
  | false, false, true => pairingEmptyLeft _ _
  | false, true, _ => pairingEmptyRight _ _

variable {i j l : ι × Bool}

/-- Units have units as values. -/
theorem collageObj_unit (i : ι × Bool) : collageObj Φ i i (collageUnit X Y i) = Y.unit i.1 :=
  match i with
  | (_, true) => rfl
  | (i, false) => Φ.obj_unit i

/-- The values of tensor products. -/
theorem collageObj_tensor (a : collageHom X Y i j) (b : collageHom X Y j l) :
    collageObj Φ i l ((collagePairing Φ i j l).obj a b) =
      Y.tensor (collageObj Φ i j a) (collageObj Φ j l b) :=
  match l, j, i, a, b with
  | (_, true), _, _, _, _ => rfl
  | (_, false), (_, false), (_, false), a, b => Φ.obj_tensor a b

/-- The values of tensor products with an object on the left. -/
theorem cell_collageFun_left (a : collageHom X Y i j) {x y : collageHom X Y j l} {p q : x ⟶ y}
    (η : p ⟶ q) :
    cell (((collageFun Φ i l).map _ _).map ((((collagePairing Φ i j l).left a).map x y).map η)) =
      cell (((Y.left (collageObj Φ i j a)).map _ _).map (((collageFun Φ j l).map x y).map η)) :=
  match l, j, i, a, x, y, p, q, η with
  | (_, true), _, _, _, _, _, _, _, _ => rfl
  | (_, false), (_, false), (_, false), a, _, _, _, _, η => cell_fn_left Φ a η

/-- The values of tensor products with an object on the right. -/
theorem cell_collageFun_right (b : collageHom X Y j l) {x y : collageHom X Y i j} {p q : x ⟶ y}
    (η : p ⟶ q) :
    cell (((collageFun Φ i l).map _ _).map ((((collagePairing Φ i j l).right b).map x y).map η)) =
      cell (((Y.right (collageObj Φ j l b)).map _ _).map (((collageFun Φ i j).map x y).map η)) :=
  match l, j, i, b, x, y, p, q, η with
  | (_, true), _, _, _, _, _, _, _, _ => rfl
  | (_, false), (_, false), (_, false), b, _, _, _, _, η => cell_fn_right Φ b η

/-- The values of interchanges. -/
theorem cell_collageFun_interchange {a a' : collageHom X Y i j} {b b' : collageHom X Y j l}
    (f : a ⟶ a') (g : b ⟶ b') :
    cell (((collageFun Φ i l).map _ _).map ((collagePairing Φ i j l).interchange f g).hom) =
      cell (Y.interchange (((collageFun Φ i j).map a a').obj f)
        (((collageFun Φ j l).map b b').obj g)).hom :=
  match l, j, i, a, a', b, b', f, g with
  | (_, true), _, _, _, _, _, _, _, _ => rfl
  | (_, false), (_, false), (_, false), _, _, _, _, f, g => cell_fn_interchange Φ f g

/-- The values of tensor products with an object on the left. -/
theorem arr_collageFun_left (a : collageHom X Y i j) {x y : collageHom X Y j l} (p : x ⟶ y) :
    arr (((collageFun Φ i l).map _ _).obj ((((collagePairing Φ i j l).left a).map x y).obj p)) =
      arr (((Y.left (collageObj Φ i j a)).map _ _).obj (((collageFun Φ j l).map x y).obj p)) := by
  simpa only [CategoryTheory.Functor.map_id] using cell_collageFun_left Φ a (𝟙 p)

/-- The values of tensor products with an object on the right. -/
theorem arr_collageFun_right (b : collageHom X Y j l) {x y : collageHom X Y i j} (p : x ⟶ y) :
    arr (((collageFun Φ i l).map _ _).obj ((((collagePairing Φ i j l).right b).map x y).obj p)) =
      arr (((Y.right (collageObj Φ j l b)).map _ _).obj (((collageFun Φ i j).map x y).obj p)) := by
  simpa only [CategoryTheory.Functor.map_id] using cell_collageFun_right Φ b (𝟙 p)

section

variable {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j l : ι} {a a' a'' c c' : D.hom i j}
  {b b' : D.hom j l}

/-- Interchanges with equal 1-morphisms are equal. -/
theorem interchange_congr {f : a ⟶ a'} {f' : c ⟶ c'} (h : arr f = arr f') (g : b ⟶ b') :
    (D.interchange f g).hom ≍ (D.interchange f' g).hom := by
  obtain ⟨rfl, rfl, h, -⟩ := cell_eq_iff.1 h
  obtain rfl := eq_of_heq h
  rfl

open Bicategory in
/-- The interchange with a 1-morphism that is equal to a composite. -/
theorem interchange_comp_of_eq {p : a ⟶ a''} {f : a ⟶ a'} {f' : a' ⟶ a''} (h : p = f ≫ f')
    (g : b ⟶ b') :
    (D.interchange p g).hom = eqToHom (by rw [h, (D.right b).map_comp]) ≫ (α_ _ _ _).hom ≫
      (((D.right b).map a a').obj f ◁ (D.interchange f' g).hom) ≫ (α_ _ _ _).inv ≫
      ((D.interchange f g).hom ▷ ((D.right b').map a' a'').obj f') ≫ (α_ _ _ _).hom ≫
      eqToHom (by rw [h, (D.right b').map_comp]) := by
  subst h
  exact D.interchange_comp_left f f' g

end

/-- The collage. -/
def collage : LinearGrayCat.{w, u} k (ι × Bool) where
  hom := collageHom X Y
  unit := collageUnit X Y
  tensor {i j l} := (collagePairing Φ i j l).obj
  tensor_assoc {i j l m} a b c :=
    match m, l, j, i, a, b, c with
    | (_, true), _, _, _, a, b, c =>
      (congrArg (Y.tensor · c) (collageObj_tensor Φ a b)).trans (Y.tensor_assoc _ _ c)
    | (_, false), (_, false), (_, false), (_, false), a, b, c => X.tensor_assoc a b c
  unit_tensor {i j} a :=
    match j, i, a with
    | (_, true), i, a => (congrArg (Y.tensor · a) (collageObj_unit Φ i)).trans (Y.unit_tensor a)
    | (_, false), (_, false), a => X.unit_tensor a
  tensor_unit {i j} a :=
    match j, i, a with
    | (_, true), _, a => Y.tensor_unit a
    | (_, false), (_, false), a => X.tensor_unit a
  left {i j l} := (collagePairing Φ i j l).left
  right {i j l} := (collagePairing Φ i j l).right
  left_unit {i j} x y :=
    match j, i, x, y with
    | (_, true), i, x, y =>
      (congr_arg_heq (fun a => (Y.left a).map x y) (collageObj_unit Φ i)).trans (Y.left_unit x y)
    | (_, false), (_, false), x, y => X.left_unit x y
  right_unit {i j} x y :=
    match j, i, x, y with
    | (_, true), _, x, y => Y.right_unit x y
    | (_, false), (_, false), x, y => X.right_unit x y
  left_tensor {i j l m} a b x y :=
    match m, l, j, i, a, b, x, y with
    | (_, true), _, _, _, a, b, x, y => (Y.left_tensor _ _ x y).trans
      (congr_arg_heq (fun a => (Y.left a).map x y) (collageObj_tensor Φ a b)).symm
    | (_, false), (_, false), (_, false), (_, false), a, b, x, y => X.left_tensor a b x y
  right_tensor {i j l m} a b x y :=
    match m, l, j, i, a, b, x, y with
    | (_, true), _, _, _, a, b, x, y => heq_functor
      ((congrArg (Y.tensor · b) (collageObj_tensor Φ x a)).trans (Y.tensor_assoc _ _ b))
      ((congrArg (Y.tensor · b) (collageObj_tensor Φ y a)).trans (Y.tensor_assoc _ _ b))
      fun η => (cell_map_congr (Y.right b) (cell_collageFun_right Φ a η)).trans
        (cell_right_tensor Y _ b _)
    | (_, false), (_, false), (_, false), (_, false), a, b, x, y => X.right_tensor a b x y
  left_right {i j l m} a b x y :=
    match m, l, j, i, a, b, x, y with
    | (_, true), _, _, _, a, b, x, y => heq_functor
      ((Y.tensor_assoc _ _ b).symm.trans (congrArg (Y.tensor · b) (collageObj_tensor Φ a x).symm))
      ((Y.tensor_assoc _ _ b).symm.trans (congrArg (Y.tensor · b) (collageObj_tensor Φ a y).symm))
      fun η => (cell_left_right Y _ b _).trans
        (cell_map_congr (Y.right b) (cell_collageFun_left Φ a η)).symm
    | (_, false), (_, false), (_, false), (_, false), a, b, x, y => X.left_right a b x y
  interchange {i j l _ _ _ _} f g := (collagePairing Φ i j l).interchange f g
  interchange_natural_left {i j l a a' b b' f f'} η g :=
    match l, j, i, a, a', b, b', f, f', η, g with
    | (_, true), j, i, a, a', _, _, _, _, η, g =>
      Y.interchange_natural_left (((collageFun Φ i j).map a a').map η) g
    | (_, false), (_, false), (_, false), _, _, _, _, _, _, η, g => X.interchange_natural_left η g
  interchange_natural_right {i j l a a' b b'} f {g g'} θ :=
    match l, j, i, a, a', b, b', f, g, g', θ with
    | (_, true), _, _, _, _, _, _, _, _, _, θ => Y.interchange_natural_right _ θ
    | (_, false), (_, false), (_, false), _, _, _, _, f, _, _, θ => X.interchange_natural_right f θ
  interchange_comp_left {i j l a a' a'' b b'} f f' g :=
    match l, j, i, a, a', a'', b, b', f, f', g with
    | (_, true), j, i, _, _, _, _, _, f, f', g =>
      interchange_comp_of_eq Y ((collageFun Φ i j).map_comp f f') g
    | (_, false), (_, false), (_, false), _, _, _, _, _, f, f', g => X.interchange_comp_left f f' g
  interchange_comp_right {i j l a a' b b' b''} f g g' :=
    match l, j, i, a, a', b, b', b'', f, g, g' with
    | (_, true), _, _, _, _, _, _, _, _, g, g' => Y.interchange_comp_right _ g g'
    | (_, false), (_, false), (_, false), _, _, _, _, _, f, g, g' => X.interchange_comp_right f g g'
  left_interchange {h i j l} c {a a' b b'} f g :=
    match l, j, i, h, c, a, a', b, b', f, g with
    | (_, true), _, _, _, c, _, _, _, _, f, g => (Y.left_interchange _ _ g).trans
      (interchange_congr Y (arr_collageFun_left Φ c f).symm g)
    | (_, false), (_, false), (_, false), (_, false), c, _, _, _, _, f, g =>
      X.left_interchange c f g
  right_interchange {i j l m} c {a a' b b'} f g :=
    match m, l, j, i, c, a, a', b, b', f, g with
    | (_, true), _, _, _, c, _, _, _, _, f, g =>
      (cell_eq_iff.1 ((cell_map_congr (Y.right c) (cell_collageFun_interchange Φ f g)).trans
        (cell_right_interchange Y c _ _))).2.2.2.2
    | (_, false), (_, false), (_, false), (_, false), c, _, _, _, _, f, g =>
      X.right_interchange c f g
  middle_interchange {h i j l} c {a a' b b'} f g :=
    match l, j, i, h, c, a, a', b, b', f, g with
    | (_, true), _, _, _, c, _, _, _, _, f, g =>
      (interchange_congr Y (arr_collageFun_right Φ c f) g).trans (Y.middle_interchange _ _ g)
    | (_, false), (_, false), (_, false), (_, false), c, _, _, _, _, f, g =>
      X.middle_interchange c f g

/-- The strict functor from the collage to `Y`. -/
def collageProj : LinearGrayCat.Functor (collage Φ) Y Prod.fst where
  obj := collageObj Φ
  fn := collageFun Φ
  obj_unit := collageObj_unit Φ
  obj_tensor := collageObj_tensor Φ
  fn_left a x y := heq_functor (collageObj_tensor Φ a x) (collageObj_tensor Φ a y)
    fun η => cell_collageFun_left Φ a η
  fn_right b x y := heq_functor (collageObj_tensor Φ x b) (collageObj_tensor Φ y b)
    fun η => cell_collageFun_right Φ b η
  fn_interchange f g := (cell_eq_iff.1 (cell_collageFun_interchange Φ f g)).2.2.2.2

/-! ### Functors between collages -/

variable {Φ} {X' : LinearGrayCat.{w, u} k ι} (Θ : X ⟶ X') {Φ' : X' ⟶ Y}

/-- The maps of objects. -/
def collageMapObj (i j : ι × Bool) : collageHom X Y i j → collageHom X' Y i j :=
  match (motive := ∀ c b, collageHom X Y (i.1, b) (j.1, c) → collageHom X' Y (i.1, b) (j.1, c))
    j.2, i.2 with
  | true, _ => id
  | false, false => Θ.obj i.1 j.1
  | false, true => id

/-- The 2-functors. -/
def collageMapFun (i j : ι × Bool) :
    LinearTwoFun (collageHom X Y i j) (collageHom X' Y i j) (collageMapObj Θ i j) :=
  match (motive := ∀ c b, LinearTwoFun (collageHom X Y (i.1, b) (j.1, c))
    (collageHom X' Y (i.1, b) (j.1, c)) (collageMapObj Θ (i.1, b) (j.1, c))) j.2, i.2 with
  | true, _ => LinearTwoFun.id _
  | false, false => Θ.fn i.1 j.1
  | false, true => LinearTwoFun.id _

variable {Θ}

/-- The strict functor of collages of a factorisation. -/
def collageMap (h : Θ ≫ Φ' = Φ) : LinearGrayCat.Functor (collage Φ) (collage Φ') where
  obj := collageMapObj Θ
  fn := collageMapFun Θ
  obj_unit i :=
    match i with
    | (_, true) => rfl
    | (i, false) => Θ.obj_unit i
  obj_tensor {i j l} a b := by
    subst h
    exact match l, j, i, a, b with
    | (_, true), (_, true), _, _, _ => rfl
    | (_, true), (_, false), (_, false), _, _ => rfl
    | (_, false), (_, false), (_, false), a, b => Θ.obj_tensor a b
  fn_left {i j l} a x y := by
    subst h
    exact match l, j, i, a, x, y with
    | (_, true), (_, true), _, _, _, _ => HEq.rfl
    | (_, true), (_, false), (_, false), _, _, _ => HEq.rfl
    | (_, false), (_, false), (_, false), a, x, y => Θ.fn_left a x y
  fn_right {i j l} b x y := by
    subst h
    exact match l, j, i, b, x, y with
    | (_, true), (_, true), _, _, _, _ => HEq.rfl
    | (_, true), (_, false), (_, false), _, _, _ => HEq.rfl
    | (_, false), (_, false), (_, false), b, x, y => Θ.fn_right b x y
  fn_interchange {i j l a a' b b'} p q := by
    subst h
    exact match l, j, i, a, a', b, b', p, q with
    | (_, true), (_, true), _, _, _, _, _, _, _ => HEq.rfl
    | (_, true), (_, false), (_, false), _, _, _, _, _, _ => HEq.rfl
    | (_, false), (_, false), (_, false), _, _, _, _, p, q => Θ.fn_interchange p q

end FurtherProofs.GrayCategories
