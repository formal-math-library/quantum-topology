import Canon.Lemmas.JonesApproximation.PlatFormula.Circles
import Canon.Lemmas.JonesApproximation.PlatFormula.Transfer
import Canon.Lemmas.JonesRep.WordMatrix
import Canon.Lemmas.UnitaryApprox.Algebraic

/-!
# The Jones polynomial of a plat closure as a matrix entry of the path model

For a braid word `w` on `2n` strands the Jones polynomial of its plat closure, evaluated with
`A⁻²` as the square root of the variable, where `A = i e^{-πi/(2k)}`, is a unit multiple of one
entry of the unitary matrix by which the braid of `w` acts on the path model at level `k`: the
entry at the walk `1, 2, 1, 2, …, 1`, which stands for the caps and the cups of the plat closure.

## Main statements

* `JonesApproximation.platWordMatrix_eq_map_star_wordMatrix`: the matrix that the Kauffman
  bracket gives to a braid word is the entrywise conjugate of the matrix of the word in the path
  model.
* `JonesApproximation.eval₂_jones_platClosure`: the plat formula
  `V(plat w)(A⁻²) = (-A³) ^ (-writhe) * d ^ (n - 1) * conj ⟨zig| ρ(w) |zig⟩`, `d = 2 cos(π/k)`.
* `JonesApproximation.exists_eval₂_jones_platClosure_eq`: the same with the phase
  `ω = (-A³) ^ (-writhe)` packaged: `‖ω‖ = 1` and `ω ^ (4k) = 1`.
* `JonesApproximation.norm_neg_kauffmanA_sq_sub_inv_sq`: `‖-A² - A⁻²‖ = 2 cos(π/k)`.
-/

namespace JonesApproximation

open JonesRep Diagram LinkPoly LaurentPolynomial

/-- The product of the matrices that the Kauffman bracket gives to the letters of a braid word
is the entrywise conjugate of the matrix of the word in the path model. -/
theorem platWordMatrix_eq_map_star_wordMatrix (k n ℓ : ℕ) (w : List (Fin (n - 1) × Bool)) :
    platWordMatrix k n ℓ w = (wordMatrix k n ℓ w).map star :=
  platWordMatrix_eq_map_star k n ℓ w

/-- **The plat formula.** Let `3 ≤ k`, `A = i e^{-πi/(2k)}` and `d = 2 cos(π/k)`. For a braid
word `w` on `2n` strands, `n ≥ 1`, and any orientation of its plat closure, the Jones polynomial
of the plat closure, evaluated with `A⁻²` as the square root of the variable, is
`(-A³) ^ (-writhe) * d ^ (n - 1)` times the complex conjugate of the entry of the matrix of `w`
in the path model at the walk `1, 2, 1, …, 2, 1` of `2n` steps. -/
theorem eval₂_jones_platClosure (k n : ℕ) (hk : 3 ≤ k) (hn : 1 ≤ n)
    (w : List (Fin (2 * n - 1) × Bool)) (o : (Braid.platClosure n w).Orientation) :
    eval₂ (Int.castRingHom ℂ) ((Units.mk0 (kauffmanA k) (kauffmanA_ne_zero k))⁻¹ ^ 2)
        (jones (Braid.platClosure n w) o) =
      (((-(Units.mk0 (kauffmanA k) (kauffmanA_ne_zero k)) ^ 3) ^
          (-(Braid.platClosure n w).writhe o) : ℂˣ) : ℂ) *
        ((2 * Real.cos (Real.pi / k) : ℝ) : ℂ) ^ (n - 1) *
        star (wordMatrix k (2 * n) 1 w (zigzag k n hk) (zigzag k n hk)) := by
  rw [eval₂_jones_platClosure_of_circles k n hk hn w o fun s => by
      rw [Braid.numCircles_platClosure_eq_platLoops w s]
      exact two_mul_cos_pow_platLoops k n hk _,
    platWordMatrix_eq_map_star_wordMatrix]
  rfl

/-- The number `A = i e^{-πi/(2k)}` has absolute value one. -/
theorem norm_kauffmanA_eq_one (k : ℕ) : ‖kauffmanA k‖ = 1 := by
  unfold kauffmanA
  rw [norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

/-- The absolute value of the loop value `-A² - A⁻²` at `A = i e^{-πi/(2k)}` is `2 cos(π/k)`. -/
theorem norm_neg_kauffmanA_sq_sub_inv_sq {k : ℕ} (hk : 3 ≤ k) :
    ‖-kauffmanA k ^ 2 - (kauffmanA k)⁻¹ ^ 2‖ = 2 * Real.cos (Real.pi / k) := by
  have h : -kauffmanA k ^ 2 - (kauffmanA k)⁻¹ ^ 2 = ((2 * Real.cos (Real.pi / k) : ℝ) : ℂ) := by
    linear_combination -kauffmanA_sq_add_inv_sq k
  rw [h, Complex.norm_real, Real.norm_of_nonneg (two_mul_cos_pos hk).le]

/-- **The plat formula, with its phase packaged.** The Jones polynomial of the plat closure of
a braid word on `2n` strands, evaluated with `A⁻²` as the square root of the variable, is
`ω * d ^ (n - 1)` times the complex conjugate of the entry of the matrix of the word at the walk
`1, 2, 1, …, 2, 1`, for a complex number `ω` of absolute value one with `ω ^ (4k) = 1`. -/
theorem exists_eval₂_jones_platClosure_eq (k n : ℕ) (hk : 3 ≤ k) (hn : 1 ≤ n)
    (w : List (Fin (2 * n - 1) × Bool)) (o : (Braid.platClosure n w).Orientation) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω ^ (4 * k) = 1 ∧
      eval₂ (Int.castRingHom ℂ) ((Units.mk0 (kauffmanA k) (kauffmanA_ne_zero k))⁻¹ ^ 2)
          (jones (Braid.platClosure n w) o) =
        ω * ((2 * Real.cos (Real.pi / k) : ℝ) : ℂ) ^ (n - 1) *
          star (wordMatrix k (2 * n) 1 w (zigzag k n hk) (zigzag k n hk)) := by
  refine ⟨_, ?_, ?_, eval₂_jones_platClosure k n hk hn w o⟩
  · rw [Units.val_zpow_eq_zpow_val, norm_zpow, Units.val_neg, Units.val_pow_eq_pow_val,
      Units.val_mk0, norm_neg, norm_pow, norm_kauffmanA_eq_one, one_pow, one_zpow]
  · have e1 : (-1 : ℂ) ^ (4 * k) = 1 := by
      rw [pow_mul]
      norm_num
    have e2 : (kauffmanA k ^ 3) ^ (4 * k) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, kauffmanA_pow_four_mul, one_pow]
    have h1 : (-kauffmanA k ^ 3) ^ (4 * k) = 1 := by
      rw [neg_pow, e1, e2, one_mul]
    rw [Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      Units.val_neg, Units.val_pow_eq_pow_val, Units.val_mk0, h1, one_zpow]

end JonesApproximation
