/-
The operators of braid words in the Ising representation: notion of the proofs and official one.
-/
import Canon.Lemmas.BraidRep.IsingOp
import Canon.Published2.GaussianBraid
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The Ising representation

The proofs on the Ising representation of the braid groups give every braid word an operator on the
functions on `(ℤ/2)ⁿ`.  Up to a power of the square root of two, it is the image of the braid in the
official Gaussian representation for `m = 2` and `q = -i`.

## Main result

* `Published2.Links.GaussianBraid.isingWord_eq_smul_representation`.
-/

namespace Published2.Links.GaussianBraid

open BraidRep Braid.BraidGroup Published2.GaussianBraid

variable {n : ℕ} {χ : AddChar (ZMod 2) ℂ}

/-- The number `-i` is a root of unity of order four. -/
theorem isPrimitiveRoot_neg_I : IsPrimitiveRoot (-Complex.I) (if Even 2 then 2 * 2 else 2) := by
  rw [if_pos even_two]
  exact Complex.isPrimitiveRoot_neg_I

/-- The operators of neighbouring generators anticommute: they satisfy the official relation. -/
theorem shiftClock_mul_shiftClock (hχ : χ 1 = -1) (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    shiftClock χ i 1 * shiftClock χ j 1 =
      (-Complex.I) ^ 2 • (shiftClock χ j 1 * shiftClock χ i 1) := by
  rw [neg_sq, Complex.I_sq, shiftClock_one_anticomm hχ j i (Or.inr h.symm)]
  module

/-- **The Ising representation.**  For the character of `ℤ/2` that is not trivial, the operator of a
braid word in the proofs is a power of the square root of two times the image of its braid in the
official Gaussian representation for `m = 2` and the root of unity `-i`. -/
theorem isingWord_eq_smul_representation (hχ : χ 1 = -1) (w : List (Fin (n - 1) × Bool)) :
    isingWord χ w = ((√(2 : ℕ) : ℝ) : ℂ) ^ w.length •
      (representation isPrimitiveRoot_neg_I
        (fun i => (pow_two _).trans (shiftClock_one_mul_self χ i)) (shiftClock_mul_shiftClock hχ)
        (fun i j h => shiftClock_comm χ i j h 1 1) (mk n (FreeGroup.mk w)) :
          Module.End ℂ ((Fin n → ZMod 2) → ℂ)) := by
  have h0 : ((√(2 : ℕ) : ℝ) : ℂ) ≠ 0 := by simp
  rw [representation, lift_mk, FreeGroup.lift_mk]
  induction w with
  | nil => simp [isingWord]
  | cons a w ih =>
    obtain ⟨i, b⟩ := a
    rw [isingWord, ih, List.map_cons, List.prod_cons, Units.val_mul, List.length_cons, pow_succ',
      ← smul_mul_smul_comm]
    congr 1
    cases b
    · change _ = _ • _ • _
      rw [smul_inv_smul₀ h0]
      simp [quadraticSum, Finset.sum_range_succ]
    · change _ = _ • _ • _
      rw [smul_inv_smul₀ h0]
      rw [quadraticSum, Finset.sum_range_succ, Finset.sum_range_one, cond_true]
      simp only [zero_pow two_ne_zero, pow_zero, one_pow, pow_one, one_smul]

end Published2.Links.GaussianBraid
