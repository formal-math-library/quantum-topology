/-
Numbers of the places in a product of finite families.
-/
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Places in products

The places in a product of families with `m` and `n` members are the numbers below `m * n`; such a
number gives the places `c.divNat` and `c.modNat` in the two factors.  Here are the laws that make
products of families strictly associative and unital.

* `FurtherProofs.GrayCategories.index_ext`, `FurtherProofs.GrayCategories.exists_index`: places
  in a product are pairs of places.
* `FurtherProofs.GrayCategories.index_assoc`: products of three factors.
-/

namespace FurtherProofs.GrayCategories

variable {m n l : ℕ}

/-- The two numbers of a place in a product determine it. -/
theorem index_ext {c c' : Fin (m * n)} (h : c.divNat = c'.divNat) (h' : c.modNat = c'.modNat) :
    c = c' :=
  finProdFinEquiv.symm.injective (Prod.ext h h')

/-- Every pair of numbers is a place in a product. -/
theorem exists_index (s : Fin m) (t : Fin n) : ∃ c : Fin (m * n), c.divNat = s ∧ c.modNat = t :=
  ⟨finProdFinEquiv (s, t), congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (s, t)),
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (s, t))⟩

/-- The numbers of a place in a product with one place on the left. -/
theorem index_one_mul {c : Fin (1 * n)} {c' : Fin n} (h : (c : ℕ) = c') : c.modNat = c' :=
  Fin.ext (by simp [h, Nat.mod_eq_of_lt])

/-- The numbers of a place in a product with one place on the right. -/
theorem index_mul_one {c : Fin (m * 1)} {c' : Fin m} (h : (c : ℕ) = c') : c.divNat = c' :=
  Fin.ext (by simp [h])

/-- The numbers of a place in a product of three factors. -/
theorem index_assoc {c : Fin (m * n * l)} {c' : Fin (m * (n * l))} (h : (c : ℕ) = c') :
    c.divNat.divNat = c'.divNat ∧ c.divNat.modNat = c'.modNat.divNat ∧
      c.modNat = c'.modNat.modNat := by
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
  · simp [Nat.div_div_eq_div_mul, h, Nat.mul_comm]
  · simp [Nat.mod_mul_left_div_self, h]
  · simp [h]

end FurtherProofs.GrayCategories
