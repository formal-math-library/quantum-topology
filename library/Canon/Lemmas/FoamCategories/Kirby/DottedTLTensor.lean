/-
The generators among parallel strands as tensor products.
-/
import Canon.FoamCategories.Kirby.DottedTemperleyLieb

/-!
# The generators among parallel strands as tensor products

In the dotted Temperley–Lieb category a dot, cup or cap with `a` strands on its left and `b` on its
right is the tensor product of the dot, cup or cap with the identities of `cᵃ` and `cᵇ`. The tensor
product writes its second factor first.

## Main results

* `FoamCat.ShiftedDottedTL.gen_eq_tensor`: the formula for the generators between shifted objects.
-/

noncomputable section

open CategoryTheory MonoidalCategory PresentedBicategory

namespace FoamCat

variable {k : Type} [CommRing k]

/-- The tensor product of powers of `c`. -/
theorem DottedTL.obj_tensor_tensor {a b n m : ℕ} (h : a + n + b = m) :
    obj k b ⊗ obj k n ⊗ obj k a = obj k m :=
  Subtype.ext (eq_of_length_eq (by
    change ((word a ++ word n) ++ word b).length = (word m).length
    simp [word, h]))

/-- A dot, cup or cap among strands is the tensor product of the dot, cup or cap with the
identities of the powers of `c` on its two sides. -/
theorem DottedTL.gen_eq_tensor {n m : ℕ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) :
    gen (k := k) g a b hn hm = eqToHom (obj_tensor_tensor hn).symm ≫
      obj k b ◁ gen g 0 0 (by simp) (by simp) ▷ obj k a ≫ eqToHom (obj_tensor_tensor hm) := by
  let O (n : ℕ) : pt k ⟶ pt k := obj k n
  have hG := isDiag_layer (g := g) (a := 0) (b := 0) (n := g.dom) (m := g.cod) (by simp) (by simp)
  have h₁ := cell_whiskerRight (f := O g.dom) (g := O g.cod) (O a) (prod_mem_cells (k := k) hG)
  have h₂ := (congrArg (Bicategory.whiskerLeft (O b)) h₁).trans (whiskerLeft_cell (O b) _)
  have e₁ := eqToHom_eq_cell (f := O n) (g := O b ≫ O g.dom ≫ O a) (obj_tensor_tensor hn).symm
  have e₂ := eqToHom_eq_cell (f := O b ≫ O g.cod ≫ O a) (g := O m) (obj_tensor_tensor hm)
  refine .trans ?_ congr($e₁ ≫ $h₂ ≫ $e₂).symm
  rw [cell_comp_cell, cell_comp_cell]
  exact cell_congr (by simp [layer, diagram, O, obj, word])

/-- A dot, cup or cap among strands between shifted powers of `c` is the tensor product of the dot,
cup or cap with the identities of the powers of `c` on its two sides. -/
theorem ShiftedDottedTL.gen_eq_tensor {n m : ℕ} {t s : ℤ} (g : DottedTLGen) (a b : ℕ)
    (hn : a + g.dom + b = n) (hm : a + g.cod + b = m) (hd : g.degree = t - s) :
    (gen (k := k) g a b hn hm hd).1 = eqToHom (DottedTL.obj_tensor_tensor hn).symm ≫
      DottedTL.obj k b ◁ DottedTL.gen g 0 0 (by simp) (by simp) ▷ DottedTL.obj k a ≫
        eqToHom (DottedTL.obj_tensor_tensor hm) :=
  DottedTL.gen_eq_tensor g a b hn hm

end FoamCat
