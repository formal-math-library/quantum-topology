/-
The products of squares between points of a linear Gray category.
-/
import Canon.HigherFusion.FusionTwo.Classification.UnitMap
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Gray
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Path.Basic
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Path.Paste

/-!
# Products of squares

Squares between points are composed side by side, and their 1-morphisms are multiplied with squares
on both sides.

## Main definitions

* `PathObj.unit`, `PathObj.tensor`: the product of squares.
* `PathObj.Hom.left`, `PathObj.Hom.right`: the products of squares and 1-morphisms of squares.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells GrayWords
open UniversalMonoid (word word_comp word_eqToHom word_injective)
open LinearTwoCat (heq_obj)
open CoherentSections (isEquivalence_eqToHom isEquivalence_map)

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {t : ι}
  {p : ∀ i, D.hom i t} {i j l m : ι}

/-- Two factors in the middle of a product of four are replaced. -/
theorem mul_middle {M : Type*} [Monoid M] {a b c d b' c' : M} (h : b * c = b' * c') :
    a * b * (c * d) = a * b' * (c' * d) := by
  rw [mul_assoc, ← mul_assoc b, h, mul_assoc, mul_assoc]

namespace PathObj

/-- Squares are equal if their sides and the words of their comparisons are. -/
theorem ext_word {x y : PathObj D p i j} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd)
    (h : word x.arrow = word y.arrow) : x = y := by
  obtain ⟨a, b, f, hf⟩ := x
  obtain ⟨a', b', f', hf'⟩ := y
  obtain rfl : a = a' := h₁
  obtain rfl : b = b' := h₂
  obtain rfl : f = f' := word_injective h
  rfl

variable (D p i) in
/-- The square of a unit. -/
def unit : PathObj D p i i where
  fst := D.unit i
  snd := D.unit t
  arrow := eqToHom ((D.unit_tensor (p i)).trans (D.tensor_unit (p i)).symm)
  isEquivalence := isEquivalence_eqToHom _

/-- The product of two squares. -/
def tensor (x : PathObj D p i j) (y : PathObj D p j l) : PathObj D p i l where
  fst := D.tensor x.fst y.fst
  snd := D.tensor x.snd y.snd
  arrow := paste x.arrow y.arrow
  isEquivalence := (isEquivalence_eqToHom _).comp ((isEquivalence_map _ y.isEquivalence).comp
    ((isEquivalence_eqToHom _).comp ((isEquivalence_map _ x.isEquivalence).comp
      (isEquivalence_eqToHom _))))

/-- Unit squares are neutral on the left. -/
theorem unit_tensor (x : PathObj D p i j) : tensor (unit D p i) x = x :=
  ext_word (D.unit_tensor _) (D.unit_tensor _) (by
    rw [tensor, word_paste]
    simp only [unit, word_unit_left, obj_eqToHom, word_eqToHom, mul_one])

/-- Unit squares are neutral on the right. -/
theorem tensor_unit (x : PathObj D p i j) : tensor x (unit D p j) = x :=
  ext_word (D.tensor_unit _) (D.tensor_unit _) (by
    rw [tensor, word_paste]
    simp only [unit, word_unit_right, obj_eqToHom, word_eqToHom, one_mul])

/-- The product of squares is associative. -/
theorem tensor_assoc (x : PathObj D p i j) (y : PathObj D p j l) (z : PathObj D p l m) :
    tensor (tensor x y) z = tensor x (tensor y z) :=
  ext_word (D.tensor_assoc _ _ _) (D.tensor_assoc _ _ _) (by
    simp only [tensor, word_paste]
    simp only [paste, LinearTwoFun.map_comp, obj_eqToHom, word_comp, word_eqToHom, one_mul, mul_one,
      mul_assoc, word_tensor_left, word_tensor_right, word_left_right])

namespace Hom

/-- The product of a square and a 1-morphism of squares. -/
def left (a : PathObj D p i j) {x y : PathObj D p j l} (f : Hom x y) :
    Hom (tensor a x) (tensor a y) where
  fst := ((D.left a.fst).map _ _).obj f.fst
  snd := ((D.left a.snd).map _ _).obj f.snd
  iso := pasteLeft a.arrow f.iso

/-- The product of a 1-morphism of squares and a square. -/
def right {x y : PathObj D p i j} (f : Hom x y) (b : PathObj D p j l) :
    Hom (tensor x b) (tensor y b) where
  fst := ((D.right b.fst).map _ _).obj f.fst
  snd := ((D.right b.snd).map _ _).obj f.snd
  iso := pasteRight f.iso b.arrow

/-- The isomorphism of the product of a square and a 1-morphism of squares. -/
theorem cell_iso_left (a : PathObj D p i j) {x y : PathObj D p j l} (f : Hom x y) :
    cell (left a f).iso.hom = Cells.right (((D.right y.snd).map _ _).obj a.arrow)
        (tensorLeft D a.fst (cell f.iso.hom)) *
      Cells.left (((D.left a.fst).map _ _).obj x.arrow) (crossInv D a.arrow f.snd) :=
  cell_pasteLeft _ _

/-- The isomorphism of the product of a 1-morphism of squares and a square. -/
theorem cell_iso_right {x y : PathObj D p i j} (f : Hom x y) (b : PathObj D p j l) :
    cell (right f b).iso.hom = Cells.right (((D.right b.snd).map _ _).obj y.arrow)
        (cross D f.fst b.arrow) *
      Cells.left (((D.left x.fst).map _ _).obj b.arrow) (tensorRight D b.snd (cell f.iso.hom)) :=
  cell_pasteRight _ _

/-- The product of a square and an identity. -/
theorem left_id (a : PathObj D p i j) (x : PathObj D p j l) :
    left a (Hom.id x) = Hom.id (tensor a x) :=
  ext_cell ((D.left a.fst).map_id _) ((D.left a.snd).map_id _) (by
    rw [cell_iso_id, cell_iso_left, cell_iso_id, map_one, map_one, one_mul, Hom.id,
      crossInv_id_right, map_one])

/-- The product with a square on the left respects composition. -/
theorem left_comp (a : PathObj D p i j) {x y z : PathObj D p j l} (f : Hom x y) (g : Hom y z) :
    left a (f.comp g) = (left a f).comp (left a g) :=
  ext_cell ((D.left a.fst).map_comp _ _) ((D.left a.snd).map_comp _ _) (by
    have h := exchange_of_eq (D.tensor_assoc _ _ _).symm (((D.left a.fst).map _ _).map f.iso.hom)
      (D.interchange a.arrow g.snd).inv
    rw [← crossInv, ← mapFun_cell, (D.left a.fst).map_comp, (D.left a.fst).map_comp,
      left_comp_apply, left_comp_apply, right_comp_apply, right_comp_apply] at h
    rw [cell_iso_comp, cell_iso_left, cell_iso_left, cell_iso_left, cell_iso_comp, comp_snd,
      crossInv_comp_right, map_mul, mapFun_left, mapFun_right, map_mul, map_mul, map_mul, map_mul]
    simp only [left, tensor, left_left_right, left_tensor_left, right_tensor_left, left_right_apply,
      mapFun_cell] at h ⊢
    exact mul_middle h.symm)

/-- The product of an identity and a square. -/
theorem right_id (x : PathObj D p i j) (b : PathObj D p j l) :
    right (Hom.id x) b = Hom.id (tensor x b) :=
  ext_cell ((D.right b.fst).map_id _) ((D.right b.snd).map_id _) (by
    rw [cell_iso_id, cell_iso_right, cell_iso_id, map_one, map_one, mul_one, Hom.id,
      cross_id_left, map_one])

/-- The product with a square on the right respects composition. -/
theorem right_comp {x y z : PathObj D p i j} (f : Hom x y) (g : Hom y z) (b : PathObj D p j l) :
    right (f.comp g) b = (right f b).comp (right g b) :=
  ext_cell ((D.right b.fst).map_comp _ _) ((D.right b.snd).map_comp _ _) (by
    have h := exchange_of_eq (D.tensor_assoc _ _ _).symm (D.interchange f.fst b.arrow).hom
      (((D.right b.snd).map _ _).map g.iso.hom)
    rw [← cross, ← mapFun_cell, (D.right b.snd).map_comp, (D.right b.snd).map_comp,
      left_comp_apply, left_comp_apply, right_comp_apply, right_comp_apply] at h
    rw [cell_iso_comp, cell_iso_right, cell_iso_right, cell_iso_right, cell_iso_comp, comp_fst,
      cross_comp_left, map_mul, map_mul, mapFun_left, mapFun_right, map_mul, map_mul, map_mul]
    simp only [right, tensor, left_tensor_right, right_tensor_right,
      right_left_right, left_right_apply, mapFun_cell] at h ⊢
    exact mul_middle h.symm)

/-- 1-morphisms between equal squares are equal if their sides and isomorphisms are. -/
theorem heq {x y x' y' : PathObj D p i j} (hx : x = x') (hy : y = y') {f : Hom x y} {g : Hom x' y'}
    (h₁ : f.fst ≍ g.fst) (h₂ : f.snd ≍ g.snd) (h : cell f.iso.hom = cell g.iso.hom) : f ≍ g := by
  subst hx hy
  exact heq_of_eq (ext_cell (eq_of_heq h₁) (eq_of_heq h₂) h)

/-- The product with a unit square on the left. -/
theorem unit_left {x y : PathObj D p i j} (f : Hom x y) : left (unit D p i) f ≍ f :=
  heq (unit_tensor x) (unit_tensor y)
    (heq_obj (D.unit_tensor _) (D.unit_tensor _) (D.left_unit _ _) f.fst)
    (heq_obj (D.unit_tensor _) (D.unit_tensor _) (D.left_unit _ _) f.snd) (by
      rw [cell_iso_left]
      simp only [unit, obj_eqToHom, crossInv_eqToHom, map_one, mul_one]
      rw [mapFun_cell, right_eqToHom_of_eq (D.tensor_assoc _ _ _).symm, ← mapFun_cell]
      exact tensorLeft_unit D _)

/-- The product with a unit square on the right. -/
theorem right_unit {x y : PathObj D p i j} (f : Hom x y) : right f (unit D p j) ≍ f :=
  heq (tensor_unit x) (tensor_unit y)
    (heq_obj (D.tensor_unit _) (D.tensor_unit _) (D.right_unit _ _) f.fst)
    (heq_obj (D.tensor_unit _) (D.tensor_unit _) (D.right_unit _ _) f.snd) (by
      rw [cell_iso_right]
      simp only [unit, obj_eqToHom, cross_eqToHom, map_one, one_mul]
      rw [mapFun_cell, left_eqToHom_of_eq (D.tensor_assoc _ _ _).symm, ← mapFun_cell]
      exact tensorRight_unit D _)

/-- The product with two squares on the left. -/
theorem left_left (a : PathObj D p i j) (b : PathObj D p j l) {x y : PathObj D p l m}
    (f : Hom x y) : left a (left b f) ≍ left (tensor a b) f :=
  heq (tensor_assoc a b x).symm (tensor_assoc a b y).symm
    (heq_obj (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm (D.left_tensor _ _ _ _) f.fst)
    (heq_obj (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm (D.left_tensor _ _ _ _) f.snd)
    (cell_pasteLeft_paste _ _ _)

/-- The product with two squares on the right. -/
theorem right_right {x y : PathObj D p i j} (f : Hom x y) (a : PathObj D p j l)
    (b : PathObj D p l m) : right (right f a) b ≍ right f (tensor a b) :=
  heq (tensor_assoc x a b) (tensor_assoc y a b)
    (heq_obj (D.tensor_assoc _ _ _) (D.tensor_assoc _ _ _) (D.right_tensor _ _ _ _) f.fst)
    (heq_obj (D.tensor_assoc _ _ _) (D.tensor_assoc _ _ _) (D.right_tensor _ _ _ _) f.snd)
    (cell_pasteRight_paste _ _ _)

/-- The product with a square on each side. -/
theorem left_right (a : PathObj D p i j) {x y : PathObj D p j l} (f : Hom x y)
    (b : PathObj D p l m) : left a (right f b) ≍ right (left a f) b :=
  heq (tensor_assoc a x b).symm (tensor_assoc a y b).symm
    (heq_obj (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm (D.left_right _ _ _ _) f.fst)
    (heq_obj (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm (D.left_right _ _ _ _) f.snd)
    (cell_pasteLeft_pasteRight _ _ _)

end Hom

end PathObj

end FurtherProofs.MultifusionClassification
