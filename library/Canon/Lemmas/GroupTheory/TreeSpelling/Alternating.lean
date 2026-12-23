/-
Alternating products in a free product with a finite cyclic group.
-/
import Mathlib.GroupTheory.CoprodI
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group

/-!
# Alternating products in a free product with a finite cyclic group

The free product of a group `M` and the cyclic group of order `n` is used as a group of labels.  An
alternating product that starts and ends in the cyclic group and has only non-trivial letters does
not lie in `M`.

This file contains lemmas and auxiliary definitions only.
-/

namespace TreeSpelling

open Monoid

/-- The group `M` and the cyclic group of order `n`, as a family. -/
abbrev LabelFactor (M : Type) (n : ℕ) : Bool → Type
  | false => M
  | true => Multiplicative (ZMod n)

instance instGroupLabelFactor (M : Type) [Group M] (n : ℕ) : ∀ b, Group (LabelFactor M n b)
  | false => inferInstanceAs (Group M)
  | true => inferInstanceAs (Group (Multiplicative (ZMod n)))

variable {M : Type} [Group M] {n : ℕ}

/-- The inclusion of `M`. -/
abbrev labelIncl (M : Type) [Group M] (n : ℕ) : M →* CoprodI (LabelFactor M n) :=
  CoprodI.of (M := LabelFactor M n) (i := false)

/-- The generator of the cyclic factor. -/
abbrev labelGen (M : Type) [Group M] (n : ℕ) : CoprodI (LabelFactor M n) :=
  CoprodI.of (M := LabelFactor M n) (i := true) (Multiplicative.ofAdd (1 : ZMod n))

theorem labelGen_pow_self : labelGen M n ^ n = 1 := by
  have h : (Multiplicative.ofAdd (1 : ZMod n) : LabelFactor M n true) ^ n = 1 := by
    show (Multiplicative.ofAdd (1 : ZMod n)) ^ n = 1
    rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero]
  rw [← map_pow, h, map_one]

/-- A non-empty reduced product is not trivial. -/
theorem neWord_prod_ne_one {i j : Bool} (W : CoprodI.NeWord (LabelFactor M n) i j) :
    W.prod ≠ 1 := by
  classical
  intro h
  have h' : W.toWord = CoprodI.Word.empty :=
    CoprodI.Word.equiv.symm.injective
      (show W.toWord.prod = CoprodI.Word.prod CoprodI.Word.empty by
        rw [CoprodI.Word.prod_empty]; exact h)
  exact W.toList_ne_nil (congrArg CoprodI.Word.toList h')

/-- A reduced product that starts and ends in the cyclic factor does not lie in `M`, even after
multiplication by elements of `M` on both sides. -/
theorem incl_mul_mul_incl_ne (a c : M) (W : CoprodI.NeWord (LabelFactor M n) true true) (b : M) :
    labelIncl M n a * W.prod * labelIncl M n c ≠ labelIncl M n b := by
  classical
  intro h
  have hW : W.prod = labelIncl M n (a⁻¹ * b * c⁻¹) := by
    rw [map_mul, map_mul, map_inv, map_inv, ← h]
    group
  by_cases hm : a⁻¹ * b * c⁻¹ = 1
  · rw [hm, map_one] at hW
    exact neWord_prod_ne_one W hW
  · refine neWord_prod_ne_one (W.append Bool.noConfusion
      (.singleton (M := LabelFactor M n) (i := false) (a⁻¹ * b * c⁻¹)⁻¹ (inv_ne_one.2 hm))) ?_
    rw [CoprodI.NeWord.append_prod, CoprodI.NeWord.prod_singleton, hW]
    exact (map_mul (labelIncl M n) _ _).symm.trans (by rw [mul_inv_cancel, map_one])

/-- Small powers of the generator and of its inverse are non-trivial letters. -/
theorem zsign_pow_ne_one {r : ℕ} (hr : r + 1 < n) (b : Bool) :
    (if b then Multiplicative.ofAdd (1 : ZMod n) else (Multiplicative.ofAdd (1 : ZMod n))⁻¹) ^
      (r + 1) ≠ 1 := by
  have h : ¬ n ∣ r + 1 := Nat.not_dvd_of_pos_of_lt r.succ_pos hr
  rw [← ZMod.natCast_eq_zero_iff] at h
  cases b
  · simp only [Bool.false_eq_true, if_false, inv_pow, ne_eq, inv_eq_one]
    rw [← ofAdd_nsmul, ofAdd_eq_one, nsmul_one]
    exact h
  · simp only [if_true, ← ofAdd_nsmul, ne_eq, ofAdd_eq_one, nsmul_one]
    exact h

end TreeSpelling
