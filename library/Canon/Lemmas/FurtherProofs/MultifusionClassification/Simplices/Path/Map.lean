/-
The functoriality of the linear Gray category of squares between points.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.FunctorWords
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Path.Gray

/-!
# Strict functors and squares between points

A strict functor of linear Gray categories that preserves the points acts on the squares.

## Main definitions

* `pathGrayMap Φ h`: the strict functor of the linear Gray categories of squares.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells GrayWords
open GrayCategories (mkTwoFun cell_eq_iff)
open UniversalMonoid (word word_comp word_eqToHom)
open CoherentSections (isEquivalence_eqToHom isEquivalence_map)
open LinearTwoCat (heq_obj)

variable {k : Type w} [Field k] {ι : Type} {D D' : LinearGrayCat.{w, u} k ι} {t : ι}
  {p : ∀ i, D.hom i t} {p' : ∀ i, D'.hom i t} {i j l m : ι} (Φ : D ⟶ D')

section Words

variable (a : D.hom i j) {x y : D.hom j l} (f : x ⟶ y)

/-- The value of a 1-morphism tensored with an object on its left. -/
theorem word_fn_left : word (((Φ.fn i l).map _ _).obj (((D.left a).map _ _).obj f)) =
    word (((D'.left (Φ.obj i j a)).map _ _).obj (((Φ.fn j l).map _ _).obj f)) :=
  word_of_heq (Φ.obj_tensor _ _) (Φ.obj_tensor _ _) (Φ.fn_left a x y) f

/-- Whiskering on the left by the value of a 1-morphism tensored with an object on its left. -/
theorem left_fn_left : left (((Φ.fn i l).map _ _).obj (((D.left a).map _ _).obj f)) =
    left (((D'.left (Φ.obj i j a)).map _ _).obj (((Φ.fn j l).map _ _).obj f)) :=
  left_of_heq (Φ.obj_tensor _ _) (Φ.obj_tensor _ _) (Φ.fn_left a x y) f

/-- Whiskering on the right by the value of a 1-morphism tensored with an object on its left. -/
theorem right_fn_left : right (((Φ.fn i l).map _ _).obj (((D.left a).map _ _).obj f)) =
    right (((D'.left (Φ.obj i j a)).map _ _).obj (((Φ.fn j l).map _ _).obj f)) :=
  right_of_heq (Φ.obj_tensor _ _) (Φ.obj_tensor _ _) (Φ.fn_left a x y) f

end Words

section Words

variable (b : D.hom j l) {x y : D.hom i j} (f : x ⟶ y)

/-- The value of a 1-morphism tensored with an object on its right. -/
theorem word_fn_right : word (((Φ.fn i l).map _ _).obj (((D.right b).map _ _).obj f)) =
    word (((D'.right (Φ.obj j l b)).map _ _).obj (((Φ.fn i j).map _ _).obj f)) :=
  word_of_heq (Φ.obj_tensor _ _) (Φ.obj_tensor _ _) (Φ.fn_right b x y) f

/-- Whiskering on the left by the value of a 1-morphism tensored with an object on its right. -/
theorem left_fn_right : left (((Φ.fn i l).map _ _).obj (((D.right b).map _ _).obj f)) =
    left (((D'.right (Φ.obj j l b)).map _ _).obj (((Φ.fn i j).map _ _).obj f)) :=
  left_of_heq (Φ.obj_tensor _ _) (Φ.obj_tensor _ _) (Φ.fn_right b x y) f

/-- Whiskering on the right by the value of a 1-morphism tensored with an object on its right. -/
theorem right_fn_right : right (((Φ.fn i l).map _ _).obj (((D.right b).map _ _).obj f)) =
    right (((D'.right (Φ.obj j l b)).map _ _).obj (((Φ.fn i j).map _ _).obj f)) :=
  right_of_heq (Φ.obj_tensor _ _) (Φ.obj_tensor _ _) (Φ.fn_right b x y) f

end Words

variable (h : ∀ i, Φ.obj i t (p i) = p' i)

namespace PathObj

/-- The value of a square. -/
def map (x : PathObj D p i j) : PathObj D' p' i j where
  fst := Φ.obj i j x.fst
  snd := Φ.obj t t x.snd
  arrow := eqToHom (by rw [← h, Φ.obj_tensor]) ≫ ((Φ.fn i t).map _ _).obj x.arrow ≫
    eqToHom (by rw [← h, Φ.obj_tensor])
  isEquivalence := (isEquivalence_eqToHom _).comp ((isEquivalence_map _ x.isEquivalence).comp
    (isEquivalence_eqToHom _))

/-- The comparison of the value of a square. -/
theorem word_map (x : PathObj D p i j) :
    word (map Φ h x).arrow = word (((Φ.fn i t).map _ _).obj x.arrow) := by
  simp only [map, word_comp, word_eqToHom, one_mul, mul_one]

/-- The value of a 1-morphism of squares. -/
def Hom.map {x y : PathObj D p i j} (f : Hom x y) :
    Hom (PathObj.map Φ h x) (PathObj.map Φ h y) where
  fst := ((Φ.fn i j).map _ _).obj f.fst
  snd := ((Φ.fn t t).map _ _).obj f.snd
  iso := renameIso (by rw [Φ.obj_tensor, h]; rfl) (by rw [Φ.obj_tensor, h]; rfl)
    (((Φ.fn i t).map _ _).mapIso f.iso)
    (by
      rw [LinearTwoFun.map_comp, word_comp, word_comp, word_map, word_fn_right, h]
      rfl)
    (by
      rw [LinearTwoFun.map_comp, word_comp, word_comp, word_map, word_fn_left, h]
      rfl)

/-- The isomorphism of the value of a 1-morphism of squares. -/
theorem Hom.cell_iso_map {x y : PathObj D p i j} (f : Hom x y) :
    cell (f.map Φ h).iso.hom = mapFun (Φ.fn i t) (cell f.iso.hom) :=
  cell_renameIso _ _ _ _ _

/-- Strict functors preserve identities of squares. -/
theorem Hom.map_id (x : PathObj D p i j) :
    Hom.map Φ h (Hom.id x) = Hom.id (PathObj.map Φ h x) :=
  ext_cell ((Φ.fn i j).map_id _) ((Φ.fn t t).map_id _) (by
    rw [cell_iso_map, cell_iso_id, cell_iso_id, map_one])

/-- Strict functors preserve composites of 1-morphisms of squares. -/
theorem Hom.map_comp {x y z : PathObj D p i j} (f : Hom x y) (g : Hom y z) :
    Hom.map Φ h (f.comp g) = (Hom.map Φ h f).comp (Hom.map Φ h g) :=
  ext_cell ((Φ.fn i j).map_comp _ _) ((Φ.fn t t).map_comp _ _) (by
    rw [cell_iso_map, cell_iso_comp, cell_iso_comp, cell_iso_map, cell_iso_map, map_mul,
      mapFun_left, mapFun_right, left_fn_right, right_fn_left, h, h]
    rfl)

/-- Whiskering on the left by the comparison of the value of a square. -/
theorem left_map_arrow (x : PathObj D p i j) {C : LinearTwoCat.{w, u} k} {F : D'.hom i t → C}
    (Ψ : LinearTwoFun (D'.hom i t) C F) :
    left ((Ψ.map _ _).obj (map Φ h x).arrow) =
      left ((Ψ.map _ _).obj (((Φ.fn i t).map _ _).obj x.arrow)) := by
  rw [map, LinearTwoFun.map_comp, obj_eqToHom, left_eqToHom_comp, LinearTwoFun.map_comp,
    obj_eqToHom, left_comp_eqToHom]

/-- Whiskering on the right by the comparison of the value of a square. -/
theorem right_map_arrow (x : PathObj D p i j) {C : LinearTwoCat.{w, u} k} {F : D'.hom i t → C}
    (Ψ : LinearTwoFun (D'.hom i t) C F) :
    right ((Ψ.map _ _).obj (map Φ h x).arrow) =
      right ((Ψ.map _ _).obj (((Φ.fn i t).map _ _).obj x.arrow)) := by
  rw [map, LinearTwoFun.map_comp, obj_eqToHom, right_eqToHom_comp, LinearTwoFun.map_comp,
    obj_eqToHom, right_comp_eqToHom]

/-- The inverse interchange with the comparison of the value of a square. -/
theorem crossInv_map_arrow (x : PathObj D p i j) {b b' : D'.hom t l} (g : b ⟶ b') :
    crossInv D' (map Φ h x).arrow g = crossInv D' (((Φ.fn i t).map _ _).obj x.arrow) g := by
  rw [map, crossInv_eqToHom_comp, crossInv_comp_eqToHom]

/-- The interchange with the comparison of the value of a square. -/
theorem cross_map_arrow (x : PathObj D p i j) {b b' : D'.hom l i} (g : b ⟶ b') :
    cross D' g (map Φ h x).arrow = cross D' g (((Φ.fn i t).map _ _).obj x.arrow) := by
  rw [map, cross_eqToHom_comp_right, cross_comp_eqToHom_right]

/-- Strict functors preserve the squares of units. -/
theorem map_unit (i : ι) : map Φ h (unit D p i) = unit D' p' i :=
  ext_word (Φ.obj_unit i) (Φ.obj_unit t) (by
    rw [word_map]
    simp only [unit, obj_eqToHom, word_eqToHom])

/-- Strict functors preserve products of squares. -/
theorem map_tensor (x : PathObj D p i j) (y : PathObj D p j l) :
    map Φ h (tensor x y) = tensor (map Φ h x) (map Φ h y) :=
  ext_word (Φ.obj_tensor _ _) (Φ.obj_tensor _ _) (by
    rw [word_map]
    simp only [tensor, word_paste]
    simp only [map, paste, LinearTwoFun.map_comp, obj_eqToHom, word_comp, word_eqToHom, one_mul,
      mul_one, word_fn_left, word_fn_right])

/-- Strict functors preserve products of squares and 1-morphisms of squares. -/
theorem Hom.map_left (a : PathObj D p i j) {x y : PathObj D p j l} (f : Hom x y) :
    Hom.map Φ h (Hom.left a f) ≍ Hom.left (PathObj.map Φ h a) (Hom.map Φ h f) :=
  heq (map_tensor Φ h a x) (map_tensor Φ h a y)
    (heq_obj (Φ.obj_tensor _ _) (Φ.obj_tensor _ _) (Φ.fn_left _ _ _) f.fst)
    (heq_obj (Φ.obj_tensor _ _) (Φ.obj_tensor _ _) (Φ.fn_left _ _ _) f.snd) (by
    rw [cell_iso_map, cell_iso_left, cell_iso_left, cell_iso_map, map_mul, left_map_arrow,
      right_map_arrow, mapFun_cell, mapFun_right_of_eq _ (D.tensor_assoc _ _ _).symm, crossInv,
      mapFun_left_of_eq _ (D.tensor_assoc _ _ _), ← mapFun_cell (Φ.fn i t) (D.interchange _ _).inv,
      ← crossInv, mapFun_crossInv, ← mapFun_cell, ← mapFun_cell, mapFun_tensorLeft, right_fn_right,
      left_fn_left, crossInv_map_arrow]
    rfl)

/-- Strict functors preserve products of 1-morphisms of squares and squares. -/
theorem Hom.map_right {x y : PathObj D p i j} (f : Hom x y) (b : PathObj D p j l) :
    Hom.map Φ h (Hom.right f b) ≍ Hom.right (Hom.map Φ h f) (PathObj.map Φ h b) :=
  heq (map_tensor Φ h x b) (map_tensor Φ h y b)
    (heq_obj (Φ.obj_tensor _ _) (Φ.obj_tensor _ _) (Φ.fn_right _ _ _) f.fst)
    (heq_obj (Φ.obj_tensor _ _) (Φ.obj_tensor _ _) (Φ.fn_right _ _ _) f.snd) (by
    rw [cell_iso_map, cell_iso_right, cell_iso_right, cell_iso_map, map_mul, left_map_arrow,
      right_map_arrow, cross, mapFun_right_of_eq _ (D.tensor_assoc _ _ _).symm, mapFun_cell,
      mapFun_left_of_eq _ (D.tensor_assoc _ _ _), ← mapFun_cell (Φ.fn i t) (D.interchange _ _).hom,
      ← cross, mapFun_cross, ← mapFun_cell, ← mapFun_cell, mapFun_tensorRight, right_fn_right,
      left_fn_left, cross_map_arrow]
    rfl)

/-- The value of a square. -/
def value (x : squares D p i j) : squares D' p' i j := map Φ h x

/-- The action on the 2-category of squares. -/
def valueFun : LinearTwoFun (squares D p i j) (squares D' p' i j) (value Φ h) :=
  mkTwoFun _ (fun x y =>
      { obj := Hom.map Φ h
        map := fun η => ((Φ.fn i j).map x.fst y.fst).map η
        map_id := fun f => ((Φ.fn i j).map x.fst y.fst).map_id f.fst
        map_comp := fun η θ => ((Φ.fn i j).map x.fst y.fst).map_comp η θ })
    (fun x y => by
      obtain ⟨h, h'⟩ := (Φ.fn i j).linear x.fst y.fst
      exact ⟨⟨h.map_add⟩, ⟨h'.map_smul⟩⟩)
    (fun x => Hom.map_id Φ h x) (fun f g => Hom.map_comp Φ h f g)
    (fun f g g' θ => cell_ext rfl rfl (heq_of_eq (Hom.map_comp Φ h f g))
      (heq_of_eq (Hom.map_comp Φ h f g')) (cell_map_whiskerLeft (Φ.fn i j) f.fst θ))
    (fun {x y z f f'} η g => cell_ext rfl rfl (heq_of_eq (Hom.map_comp Φ h f g))
      (heq_of_eq (Hom.map_comp Φ h f' g)) (cell_map_whiskerRight (Φ.fn i j) η g.fst))

end PathObj

open PathObj

/-- The strict functor of the linear Gray categories of squares. -/
def pathGrayMap : pathGray D p ⟶ pathGray D' p' where
  obj _ _ := value Φ h
  fn _ _ := valueFun Φ h
  obj_unit := map_unit Φ h
  obj_tensor a b := map_tensor Φ h a b
  fn_left a x y := functor_heq (map_tensor Φ h a x) (map_tensor Φ h a y)
    (fun f => Hom.map_left Φ h a f) fun α => mapFun_tensorLeft Φ a.fst (cell α)
  fn_right b x y := functor_heq (map_tensor Φ h x b) (map_tensor Φ h y b)
    (fun f => Hom.map_right Φ h f b) fun α => mapFun_tensorRight Φ b.fst (cell α)
  fn_interchange {_ _ _ a a' b b'} f g := cell_ext (map_tensor Φ h a b) (map_tensor Φ h a' b')
    ((heq_of_eq ((valueFun Φ h).map_comp _ _)).trans (heq_comp (map_tensor Φ h a b)
      (map_tensor Φ h a' b) (map_tensor Φ h a' b') (Hom.map_right Φ h f b) (Hom.map_left Φ h a' g)))
    ((heq_of_eq ((valueFun Φ h).map_comp _ _)).trans (heq_comp (map_tensor Φ h a b)
      (map_tensor Φ h a b') (map_tensor Φ h a' b') (Hom.map_left Φ h a g) (Hom.map_right Φ h f b')))
    (mapFun_cross Φ f.fst g.fst)

end FurtherProofs.MultifusionClassification
