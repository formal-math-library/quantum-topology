/-
Pasting squares of 1-morphisms in a linear Gray category.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Values

/-!
# Pasting of squares

Squares `a ⊗ q₂ ⟶ q₁ ⊗ b` and `x ⊗ q₃ ⟶ q₂ ⊗ y` of a linear Gray category are pasted side by side,
and so are their 1-morphisms.

## Main definitions

* `paste v u`: two squares side by side.
* `pasteLeft v e`, `pasteRight e u`: a square and a 1-morphism of squares side by side.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells GrayWords
open UniversalMonoid (word word_comp word_eqToHom word_injective)

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j l m i' j' l' m' : ι}
  {q₁ : D.hom i i'} {q₂ : D.hom j j'} {q₃ : D.hom l l'} {q₄ : D.hom m m'}

/-- Two squares side by side. -/
def paste {a : D.hom i j} {b : D.hom i' j'} {x : D.hom j l} {y : D.hom j' l'}
    (v : D.tensor a q₂ ⟶ D.tensor q₁ b) (u : D.tensor x q₃ ⟶ D.tensor q₂ y) :
    D.tensor (D.tensor a x) q₃ ⟶ D.tensor q₁ (D.tensor b y) :=
  eqToHom (D.tensor_assoc _ _ _) ≫ ((D.left a).map _ _).obj u ≫
    eqToHom (D.tensor_assoc _ _ _).symm ≫ ((D.right y).map _ _).obj v ≫
      eqToHom (D.tensor_assoc _ _ _)

/-- Two squares side by side, as a word. -/
theorem word_paste {a : D.hom i j} {b : D.hom i' j'} {x : D.hom j l} {y : D.hom j' l'}
    (v : D.tensor a q₂ ⟶ D.tensor q₁ b) (u : D.tensor x q₃ ⟶ D.tensor q₂ y) :
    word (paste v u) = word (((D.left a).map _ _).obj u) * word (((D.right y).map _ _).obj v) := by
  simp only [paste, word_comp, word_eqToHom, one_mul, mul_one]

section Paste

variable {a : D.hom i j} {b : D.hom i' j'} {x : D.hom j l} {y : D.hom j' l'}
    (v : D.tensor a q₂ ⟶ D.tensor q₁ b) (u : D.tensor x q₃ ⟶ D.tensor q₂ y)

/-- Whiskering on the left by the value of two squares side by side. -/
theorem left_map_paste {C : LinearTwoCat.{w, u} k} {F : D.hom i l' → C}
    (Φ : LinearTwoFun (D.hom i l') C F) (X : Cells C) :
    left ((Φ.map _ _).obj (paste v u)) X = left ((Φ.map _ _).obj (((D.left a).map _ _).obj u))
      (left ((Φ.map _ _).obj (((D.right y).map _ _).obj v)) X) := by
  rw [paste, Φ.map_comp, obj_eqToHom, left_eqToHom_comp, Φ.map_comp, left_comp_apply, Φ.map_comp,
    obj_eqToHom, left_eqToHom_comp, Φ.map_comp, obj_eqToHom, left_comp_eqToHom]

/-- Whiskering on the right by the value of two squares side by side. -/
theorem right_map_paste {C : LinearTwoCat.{w, u} k} {F : D.hom i l' → C}
    (Φ : LinearTwoFun (D.hom i l') C F) (X : Cells C) :
    right ((Φ.map _ _).obj (paste v u)) X = right ((Φ.map _ _).obj (((D.right y).map _ _).obj v))
      (right ((Φ.map _ _).obj (((D.left a).map _ _).obj u)) X) := by
  rw [paste, Φ.map_comp, obj_eqToHom, right_eqToHom_comp, Φ.map_comp, right_comp_apply, Φ.map_comp,
    obj_eqToHom, right_eqToHom_comp, Φ.map_comp, obj_eqToHom, right_comp_eqToHom]

/-- The inverse interchange with two squares side by side. -/
theorem crossInv_paste {z z' : D.hom l' m} (g : z ⟶ z') : crossInv D (paste v u) g =
    right (((D.right z').map _ _).obj (((D.right y).map _ _).obj v)) (tensorLeft D a
        (crossInv D u g)) *
      left (((D.right z).map _ _).obj (((D.left a).map _ _).obj u)) (crossInv D v
        (((D.left y).map _ _).obj g)) := by
  rw [paste, crossInv_eqToHom_comp, crossInv_comp_left, crossInv_eqToHom_comp,
    crossInv_comp_eqToHom, LinearTwoFun.map_comp, obj_eqToHom, right_eqToHom_comp,
    LinearTwoFun.map_comp, obj_eqToHom, right_comp_eqToHom, crossInv_middle, tensorLeft_crossInv]

/-- The interchange with two squares side by side. -/
theorem cross_paste {z z' : D.hom m i} (f : z ⟶ z') : cross D f (paste v u) =
    right (((D.left z').map _ _).obj (((D.right y).map _ _).obj v)) (cross D
        (((D.right a).map _ _).obj f) u) *
      left (((D.left z).map _ _).obj (((D.left a).map _ _).obj u)) (tensorRight D y
        (cross D f v)) := by
  rw [paste, cross_eqToHom_comp_right, cross_comp_right, cross_eqToHom_comp_right,
    cross_comp_eqToHom_right, LinearTwoFun.map_comp, obj_eqToHom, right_eqToHom_comp,
    LinearTwoFun.map_comp, obj_eqToHom, right_comp_eqToHom, cross_middle, tensorRight_cross]

end Paste

section Left

variable {a : D.hom i j} {b : D.hom i' j'} (v : D.tensor a q₂ ⟶ D.tensor q₁ b) {x x' : D.hom j l}
  {y y' : D.hom j' l'} {u : D.tensor x q₃ ⟶ D.tensor q₂ y} {u' : D.tensor x' q₃ ⟶ D.tensor q₂ y'}
  {f : x ⟶ x'} {g : y ⟶ y'}
  (e : ((D.right q₃).map _ _).obj f ≫ u' ≅ u ≫ ((D.left q₂).map _ _).obj g)

/-- A square and a 1-morphism of squares side by side. -/
def pasteLeft : ((D.right q₃).map _ _).obj (((D.left a).map _ _).obj f) ≫ paste v u' ≅
    paste v u ≫ ((D.left q₁).map _ _).obj (((D.left b).map _ _).obj g) :=
  eqToIso (word_injective (by
    simp only [word_comp, word_eqToHom, word_paste, one_mul, mul_one, mul_assoc, ← word_left_right,
      LinearTwoFun.map_comp])) ≪≫
  whiskerLeftIso (eqToHom (D.tensor_assoc _ _ _)) (whiskerRightIso (((D.left a).map _ _).mapIso e)
    (eqToHom (D.tensor_assoc _ _ _).symm ≫ ((D.right y').map _ _).obj v ≫
      eqToHom (D.tensor_assoc _ _ _))) ≪≫
  eqToIso (word_injective (by
    simp only [word_comp, word_eqToHom, one_mul, mul_one, mul_assoc, LinearTwoFun.map_comp,
      word_tensor_left])) ≪≫
  whiskerLeftIso (eqToHom (D.tensor_assoc _ _ _) ≫ ((D.left a).map _ _).obj u ≫
      eqToHom (D.tensor_assoc _ _ _).symm) (whiskerRightIso (D.interchange v g).symm
    (eqToHom (D.tensor_assoc _ _ _))) ≪≫
  eqToIso (word_injective (by
    simp only [word_comp, word_eqToHom, word_paste, one_mul, mul_one, mul_assoc, word_tensor_left]))

/-- The element of a square and a 1-morphism of squares side by side. -/
theorem cell_pasteLeft : cell (pasteLeft v e).hom =
    right (((D.right y').map _ _).obj v) (tensorLeft D a (cell e.hom)) *
      left (((D.left a).map _ _).obj u) (crossInv D v g) := by
  simp only [pasteLeft, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, eqToIso.hom,
    Iso.symm_hom, cell_comp, cell_eqToHom, one_mul, mul_one, ← left_cell, ← right_cell,
    Functor.mapIso_hom, right_eqToHom_comp, right_comp_eqToHom, left_eqToHom_comp,
    left_comp_eqToHom, left_right_apply, left_eqToHom_cell, right_eqToHom_cell, crossInv,
    mapFun_cell]

end Left

section Right

variable {a a' : D.hom i j} {b b' : D.hom i' j'} {v : D.tensor a q₂ ⟶ D.tensor q₁ b}
  {v' : D.tensor a' q₂ ⟶ D.tensor q₁ b'} {f : a ⟶ a'} {g : b ⟶ b'}
  (e : ((D.right q₂).map _ _).obj f ≫ v' ≅ v ≫ ((D.left q₁).map _ _).obj g)
  {x : D.hom j l} {y : D.hom j' l'} (u : D.tensor x q₃ ⟶ D.tensor q₂ y)

/-- A 1-morphism of squares and a square side by side. -/
def pasteRight : ((D.right q₃).map _ _).obj (((D.right x).map _ _).obj f) ≫ paste v' u ≅
    paste v u ≫ ((D.left q₁).map _ _).obj (((D.right y).map _ _).obj g) :=
  eqToIso (word_injective (by
    simp only [word_comp, word_eqToHom, word_paste, one_mul, mul_one, mul_assoc,
      word_tensor_right])) ≪≫
  whiskerLeftIso (eqToHom (D.tensor_assoc _ _ _)) (whiskerRightIso (D.interchange f u)
    (eqToHom (D.tensor_assoc _ _ _).symm ≫ ((D.right y).map _ _).obj v' ≫
      eqToHom (D.tensor_assoc _ _ _))) ≪≫
  eqToIso (word_injective (by
    simp only [word_comp, word_eqToHom, one_mul, mul_one, mul_assoc, LinearTwoFun.map_comp,
      word_tensor_right])) ≪≫
  whiskerLeftIso (eqToHom (D.tensor_assoc _ _ _) ≫ ((D.left a).map _ _).obj u ≫
      eqToHom (D.tensor_assoc _ _ _).symm) (whiskerRightIso (((D.right y).map _ _).mapIso e)
    (eqToHom (D.tensor_assoc _ _ _))) ≪≫
  eqToIso (word_injective (by
    simp only [word_comp, word_eqToHom, word_paste, one_mul, mul_one, mul_assoc,
      LinearTwoFun.map_comp, word_left_right]))

/-- The element of a 1-morphism of squares and a square side by side. -/
theorem cell_pasteRight : cell (pasteRight e u).hom =
    right (((D.right y).map _ _).obj v') (cross D f u) *
      left (((D.left a).map _ _).obj u) (tensorRight D y (cell e.hom)) := by
  simp only [pasteRight, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, eqToIso.hom,
    cell_comp, cell_eqToHom, one_mul, mul_one, ← left_cell, ← right_cell,
    Functor.mapIso_hom, right_eqToHom_comp, right_comp_eqToHom, left_eqToHom_comp,
    left_comp_eqToHom, left_right_apply, left_eqToHom_cell, right_eqToHom_cell, cross,
    mapFun_cell]

end Right

/-! ### Pasting is associative -/

section

variable {a : D.hom i j} {b : D.hom i' j'} (v : D.tensor a q₂ ⟶ D.tensor q₁ b)
    {x : D.hom j l} {y : D.hom j' l'} (u : D.tensor x q₃ ⟶ D.tensor q₂ y)
    {z z' : D.hom l m} {t t' : D.hom l' m'} {r : D.tensor z q₄ ⟶ D.tensor q₃ t}
    {r' : D.tensor z' q₄ ⟶ D.tensor q₃ t'} {f : z ⟶ z'} {g : t ⟶ t'}
    (e : ((D.right q₄).map _ _).obj f ≫ r' ≅ r ≫ ((D.left q₃).map _ _).obj g)

/-- Two squares and a 1-morphism of squares side by side. -/
theorem cell_pasteLeft_paste :
    cell (pasteLeft v (pasteLeft u e)).hom = cell (pasteLeft (paste v u) e).hom := by
  rw [cell_pasteLeft, cell_pasteLeft, cell_pasteLeft, left_map_paste, right_map_paste,
    crossInv_paste, map_mul, crossInv, mapFun_left_of_eq _ (D.tensor_assoc _ _ _), mapFun_cell,
    mapFun_right_of_eq _ (D.tensor_assoc _ _ _).symm, ← crossInv, ← mapFun_cell, ← mapFun_cell,
    ← mapFun_cell, ← tensorLeft_tensor]
  simp only [map_mul, mul_assoc, left_tensor_left, left_left_right, right_left_right,
    right_tensor_right, left_right_apply, crossInv]

end

section

variable {a a' : D.hom i j} {b b' : D.hom i' j'} {v : D.tensor a q₂ ⟶ D.tensor q₁ b}
  {v' : D.tensor a' q₂ ⟶ D.tensor q₁ b'} {f : a ⟶ a'} {g : b ⟶ b'}
  (e : ((D.right q₂).map _ _).obj f ≫ v' ≅ v ≫ ((D.left q₁).map _ _).obj g)
  {x : D.hom j l} {y : D.hom j' l'} (u : D.tensor x q₃ ⟶ D.tensor q₂ y)
  {z : D.hom l m} {t : D.hom l' m'} (r : D.tensor z q₄ ⟶ D.tensor q₃ t)

/-- A 1-morphism of squares and two squares side by side. -/
theorem cell_pasteRight_paste :
    cell (pasteRight (pasteRight e u) r).hom = cell (pasteRight e (paste u r)).hom := by
  rw [cell_pasteRight, cell_pasteRight, cell_pasteRight, left_map_paste, right_map_paste,
    cross_paste, map_mul, map_mul, map_mul, cross, cross, mapFun_cell,
    mapFun_left_of_eq _ (D.tensor_assoc _ _ _), mapFun_right_of_eq _ (D.tensor_assoc _ _ _).symm,
    ← mapFun_cell, ← mapFun_cell, ← mapFun_cell, ← tensorRight_tensor]
  simp only [mul_assoc, left_tensor_left, left_left_right, right_left_right,
    right_tensor_right, left_right_apply]

end

section

variable {a : D.hom i j} {b : D.hom i' j'} (v : D.tensor a q₂ ⟶ D.tensor q₁ b)
  {x x' : D.hom j l} {y y' : D.hom j' l'} {u : D.tensor x q₃ ⟶ D.tensor q₂ y}
  {u' : D.tensor x' q₃ ⟶ D.tensor q₂ y'} {f : x ⟶ x'} {g : y ⟶ y'}
  (e : ((D.right q₃).map _ _).obj f ≫ u' ≅ u ≫ ((D.left q₂).map _ _).obj g)
  {z : D.hom l m} {t : D.hom l' m'} (r : D.tensor z q₄ ⟶ D.tensor q₃ t)

/-- A 1-morphism of squares between two squares. -/
theorem cell_pasteLeft_pasteRight :
    cell (pasteLeft v (pasteRight e r)).hom = cell (pasteRight (pasteLeft v e) r).hom := by
  rw [cell_pasteLeft, cell_pasteRight, cell_pasteRight, cell_pasteLeft, left_map_paste,
    right_map_paste, map_mul, map_mul, map_mul, map_mul, ← tensorLeft_cross, cross, mapFun_cell,
    ← tensorRight_crossInv, crossInv,
    mapFun_left_of_eq _ (D.tensor_assoc _ _ _), mapFun_right_of_eq _ (D.tensor_assoc _ _ _).symm,
    mapFun_cell _ e.hom, mapFun_left_of_eq _ (D.tensor_assoc _ _ _),
    mapFun_right_of_eq _ (D.tensor_assoc _ _ _).symm]
  simp only [mul_assoc, left_tensor_left, left_left_right, right_left_right,
    right_tensor_right, left_right_apply, mapFun_cell, cell_left_right]

end

end FurtherProofs.MultifusionClassification
