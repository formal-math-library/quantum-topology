/-
Rows of labels under a transposition of neighbours and under the permutation of a braid.
-/
import Canon.Braid.Perm

/-!
# Rows of labels and the permutation of a braid

A row of labels `s : Fin n → X`, written as a list, is cut at two neighbouring places `i` and
`i + 1`; the transposition of these places exchanges the two labels and leaves the rest of the list
as it is.  The permutation of a braid word acts on a row letter by letter.
-/

namespace Published3

open Braid

variable {n : ℕ} {X : Type*}

/-- A row of labels is made of the labels before the place `i`, those at `i` and `i + 1`, and those
after them. -/
theorem ofFn_eq_take_append (s : Fin n → X) (i : Fin (n - 1)) :
    List.ofFn s = (List.ofFn s).take i ++ [s ⟨i, by omega⟩, s ⟨i + 1, by omega⟩] ++
      (List.ofFn s).drop (i + 2) := by
  have h1 : (List.ofFn s).drop i =
      s ⟨i, by omega⟩ :: s ⟨i + 1, by omega⟩ :: (List.ofFn s).drop (i + 2) := by
    rw [List.drop_eq_getElem_cons (by simp; omega), List.drop_eq_getElem_cons (by simp; omega)]
    simp
  conv_lhs => rw [← List.take_append_drop (i : ℕ) (List.ofFn s), h1]
  simp

/-- The transposition of the places `i` and `i + 1` exchanges the labels at these places in a
row. -/
theorem ofFn_comp_adjSwap (s : Fin n → X) (i : Fin (n - 1)) :
    List.ofFn (s ∘ BraidGroup.adjSwap n i) =
      (List.ofFn s).take i ++ [s ⟨i + 1, by omega⟩, s ⟨i, by omega⟩] ++
        (List.ofFn s).drop (i + 2) := by
  have h : ∀ j : ℕ, ∀ hj : j < n, j ≠ i → j ≠ i + 1 →
      BraidGroup.adjSwap n i ⟨j, hj⟩ = ⟨j, hj⟩ := fun j hj h₁ h₂ =>
    Equiv.swap_apply_of_ne_of_ne (by simpa [Fin.ext_iff]) (by simpa [Fin.ext_iff])
  rw [ofFn_eq_take_append (s ∘ BraidGroup.adjSwap n i) i]
  congr 1
  · congr 1
    · refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
      simp only [List.length_take, List.length_ofFn] at h₁
      simp only [List.getElem_take, List.getElem_ofFn, Function.comp_apply]
      rw [h j (by omega) (by omega) (by omega)]
    · simp [BraidGroup.adjSwap]
  · refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
    simp only [List.length_drop, List.length_ofFn] at h₁
    simp only [List.getElem_drop, List.getElem_ofFn, Function.comp_apply]
    rw [h (i + 2 + j) (by omega) (by omega) (by omega)]

end Published3

namespace Braid.BraidGroup

variable {n : ℕ}

/-- The permutation of a braid word is the product of the transpositions of its letters. -/
theorem toPerm_mk_cons (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    toPerm n (mk n (FreeGroup.mk (a :: w))) = adjSwap n a.1 * toPerm n (mk n (FreeGroup.mk w)) := by
  have h : ∀ L : List (Fin (n - 1) × Bool), toPerm n (mk n (FreeGroup.mk L)) =
      (L.map fun x => cond x.2 (adjSwap n x.1) (adjSwap n x.1)⁻¹).prod := fun L => FreeGroup.lift_mk
  have hs : (adjSwap n a.1)⁻¹ = adjSwap n a.1 := Equiv.swap_inv _ _
  simp [h, hs]

end Braid.BraidGroup
