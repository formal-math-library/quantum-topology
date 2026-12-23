/-
The determinant of centred powers.
-/
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The determinant of centred powers

## Main result

* `Homfly.SymColour.det_zpow_centred`: Vandermonde's determinant with centred exponents.
-/

namespace Homfly.SymColour

open Finset

variable {K : Type*} [Field K] {v : Kˣ}

/-- The determinant of the powers `(v ^ f_i) ^ (2 j - n)`. -/
theorem det_zpow_centred (n : ℕ) (f : Fin (n + 1) → ℤ) :
    Matrix.det (Matrix.of fun i j : Fin (n + 1) =>
        ((v ^ (f i * (2 * (j : ℕ) - n)) : Kˣ) : K)) =
      ∏ i, ∏ j ∈ Ioi i, (((v ^ (f j - f i) : Kˣ) : K) - ((v ^ (f i - f j) : Kˣ) : K)) := by
  have hM : (Matrix.of fun i j : Fin (n + 1) => ((v ^ (f i * (2 * (j : ℕ) - n)) : Kˣ) : K)) =
      Matrix.of fun i j => ((v ^ (-(n : ℤ) * f i) : Kˣ) : K) *
        Matrix.vandermonde (fun i => ((v ^ (2 * f i) : Kˣ) : K)) i j := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.vandermonde_apply, ← Units.val_pow_eq_pow_val,
      ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 2
    ring
  have hsum : ∀ g : Fin (n + 1) → Kˣ, ∏ i, ∏ j ∈ Ioi i, g i * g j = ∏ i, g i ^ n := by
    intro g
    simp only [prod_mul_distrib, prod_const]
    rw [prod_comm' (t' := univ) (s' := fun y => Iio y)
      (h := fun x y => by simp [mem_Ioi, mem_Iio]), ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [prod_const, ← pow_add, Fin.card_Ioi, Fin.card_Iio]
    congr 1
    have := i.isLt
    omega
  rw [hM, Matrix.det_mul_column, Matrix.det_vandermonde, ← Units.coe_prod,
    show (∏ i, v ^ (-(n : ℤ) * f i)) = ∏ i, ∏ j ∈ Ioi i, v ^ (-f i) * v ^ (-f j) by
      rw [hsum]
      exact prod_congr rfl fun i _ => by rw [← zpow_natCast, ← zpow_mul]; congr 1; ring]
  simp only [Units.coe_prod, ← prod_mul_distrib, mul_sub, ← Units.val_mul, ← zpow_add]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  congr 3 <;> ring

end Homfly.SymColour
