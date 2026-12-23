/-
The Möbius sum of the proofs on quiver series and the official Möbius inversion.
-/
import Canon.Lemmas.QuiverSeries.Integrality
import Canon.Published2.Plethystic.MoebiusSum

/-!
# Möbius sums of Laurent polynomials

The proofs on the generating series of quivers use Möbius inversion for integer Laurent polynomials.
It is the official one for the operations that raise the variable to a power.

## Main results

* `Published2.Links.MoebiusSum.moebiusSum_eq`: the two sums agree.
* `Published2.Links.MoebiusSum.adams_C_mul_T`: the operations of the proofs on monomials.
-/

open LaurentPolynomial

namespace Published2.Links.MoebiusSum

/-- The integer powers of the variable as a unit are its integer powers. -/
theorem coe_qUnit_zpow (n : ℤ) :
    ((QuiverSeries.qUnit ^ n : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T n := by
  have h : ((QuiverSeries.qUnit⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T (-1) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [QuiverSeries.qUnit_val, ← T_add]; exact T_zero)
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Units.val_mul, ih, QuiverSeries.qUnit_val, ← T_add]
  | pred n ih => rw [zpow_sub_one, Units.val_mul, ih, h, ← T_add, sub_eq_add_neg]

/-- The operation `ψₛ` of the proofs replaces the variable `q` by its power `qˢ`. -/
theorem adams_C_mul_T (s : ℕ) (a n : ℤ) :
    QuiverSeries.adams s (C a * T n) = C a * T (s * n) := by
  rw [map_mul, QuiverSeries.adams, QuiverSeries.evalAt_T, ← zpow_natCast, ← zpow_mul,
    coe_qUnit_zpow]
  exact congrArg (· * T (s * n)) ((eval₂_C _ _ a).trans (by simp))

/-- The Möbius sum of the proofs at `g` for a sequence of integer Laurent polynomials is the
official one for the operations that replace the variable by its powers. -/
theorem moebiusSum_eq (g : ℕ) (r : ℕ → LaurentPolynomial ℤ) :
    QuiverSeries.moebiusSum g r = Published2.Plethystic.moebiusSum QuiverSeries.adams r g :=
  Finset.sum_congr rfl fun _ _ => zsmul_eq_mul _ _

end Published2.Links.MoebiusSum
