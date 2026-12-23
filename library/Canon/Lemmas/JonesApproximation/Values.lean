import Canon.Braid.ClosureDiagram
import Canon.Braid.Plat
import Canon.JonesRep.PathModel
import Canon.LinkPoly.Jones
import Canon.Lemmas.JonesRep.LastBraid
import Canon.Lemmas.JonesRep.PathModel
import Canon.Lemmas.LinkPoly.JonesBraidEval
import Canon.Lemmas.LinkPoly.JonesInvariance

/-!
# Values of the Jones polynomial of closed braids at roots of unity

The additive approximation problems for the Jones polynomial evaluate the polynomial of the
closure of a braid word at `t = e^{2πi/k}`, with `A⁻² = -e^{πi/k}` as the square root of `t`,
where `A = i e^{-πi/(2k)}` is the number `JonesRep.kauffmanA k`.  This file computes such values.

## Main definitions

* `JonesApproximation.sqrtUnit k`: the number `A⁻²` as a unit of `ℂ`.

## Main results

* `JonesApproximation.sqrtUnit_val`, `JonesApproximation.eval₂_sqrtUnit_T`: `A⁻² = -e^{πi/k}`,
  and the value `(-1)ʲ e^{jπi/k}` of the monomial `Tʲ`.
* `JonesApproximation.eval₂_sqrtUnit_unlink`: the polynomial `(-T - T⁻¹)ⁿ` of an unlink takes the
  value `(2 cos(π/k))ⁿ`.
* `JonesApproximation.jones_closureDiagram_nil`, `JonesApproximation.jones_platClosure_nil`: the
  Jones polynomials of the two closures of a word without letters.
* `JonesApproximation.jones_closureDiagram_trefoil`,
  `JonesApproximation.jones_closureDiagram_leftTrefoil`: the Jones polynomials of the closures of
  the cube of the generator on two strands and of the cube of its inverse, and their values
  `√3 i` and `-√3 i` at `k = 6`.
* `JonesApproximation.two_mul_cos_pow_div_normFactor`: the quotient `d ^ (3n) / N` of the plat
  window in closed form, `d ^ n / sin(π/k)`.
-/

namespace JonesApproximation

open LaurentPolynomial

/-- The number `A⁻²`, for `A = i e^{-πi/(2k)}`, as a unit of the complex numbers: the value given
to the square root of the variable of the Jones polynomial. -/
noncomputable def sqrtUnit (k : ℕ) : ℂˣ :=
  (Units.mk0 (JonesRep.kauffmanA k) (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)))⁻¹ ^ 2

/-- The number `A⁻²` is `-e^{πi/k}`. -/
theorem sqrtUnit_val (k : ℕ) :
    (sqrtUnit k : ℂ) = -Complex.exp ((Real.pi / k : ℝ) * Complex.I) := by
  rw [sqrtUnit, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
  change (JonesRep.kauffmanA k)⁻¹ ^ 2 = _
  rw [inv_pow, JonesRep.kauffmanA_sq, inv_neg, ← Complex.exp_neg]
  congr 2
  push_cast
  ring

/-- The square of `A⁻²` is the point `t = e^{2πi/k}`. -/
theorem sqrtUnit_val_sq (k : ℕ) :
    (sqrtUnit k : ℂ) ^ 2 = Complex.exp (2 * Real.pi * Complex.I / k) := by
  rw [sqrtUnit_val, neg_sq, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The monomial `Tʲ` takes the value `(-1)ʲ e^{jπi/k}` when `T` is given the value `A⁻²`. -/
theorem eval₂_sqrtUnit_T (k : ℕ) (j : ℤ) :
    eval₂ (Int.castRingHom ℂ) (sqrtUnit k) (T j) =
      (-1) ^ j * Complex.exp ((j * (Real.pi / k) : ℝ) * Complex.I) := by
  rw [eval₂_T, Units.val_zpow_eq_zpow_val, sqrtUnit_val, neg_eq_neg_one_mul, mul_zpow,
    ← Complex.exp_int_mul]
  congr 2
  push_cast
  ring

/-- The loop value: `2 cos(π/k) = e^{πi/k} + e^{-πi/k}`. -/
theorem two_mul_cos_eq_exp_add_exp (k : ℕ) :
    ((2 * Real.cos (Real.pi / k) : ℝ) : ℂ) =
      Complex.exp ((Real.pi / k : ℝ) * Complex.I) +
        Complex.exp ((-(Real.pi / k) : ℝ) * Complex.I) := by
  push_cast
  rw [Complex.two_cos]

/-- The Jones polynomial `(-T - T⁻¹)ⁿ` of the unlink of `n + 1` components takes the value
`(2 cos(π/k))ⁿ`. -/
theorem eval₂_sqrtUnit_unlink (k n : ℕ) :
    eval₂ (Int.castRingHom ℂ) (sqrtUnit k) ((-T 1 - T (-1)) ^ n) =
      ((2 * Real.cos (Real.pi / k) : ℝ) : ℂ) ^ n := by
  rw [map_pow, map_sub, map_neg, eval₂_sqrtUnit_T, eval₂_sqrtUnit_T, two_mul_cos_eq_exp_add_exp]
  congr 1
  norm_num

/-- The closure of the word without letters on `n` strands is the unlink of `n` components: its
Jones polynomial is `(-T - T⁻¹) ^ (n - 1)`. -/
theorem jones_closureDiagram_nil (n : ℕ) :
    LinkPoly.jones (Braid.closureDiagram ([] : List (Fin (n - 1) × Bool)))
      (Braid.closureOrientation []) = (-T 1 - T (-1)) ^ (n - 1) := by
  have hl : (Braid.closureDiagram ([] : List (Fin (n - 1) × Bool))).loops = n := by
    simp [Braid.closureDiagram]
  rw [LinkPoly.jones_of_crossingless _ _ rfl, hl]

/-- The plat closure of the word without letters on `2n` strands is the unlink of `n`
components: its Jones polynomial is `(-T - T⁻¹) ^ (n - 1)`, whatever the orientation. -/
theorem jones_platClosure_nil (n : ℕ) (o : (Braid.platClosure n []).Orientation) :
    LinkPoly.jones (Braid.platClosure n []) o = (-T 1 - T (-1)) ^ (n - 1) := by
  have hl : (Braid.platClosure n []).loops = n := by simp [Braid.platClosure]
  rw [LinkPoly.jones_of_crossingless _ _ rfl, hl]

/-- The closure of the cube of the generator on two strands, the right-handed trefoil, has the
Jones polynomial `t + t³ - t⁴`. -/
theorem jones_closureDiagram_trefoil :
    LinkPoly.jones
        (Braid.closureDiagram ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)))
        (Braid.closureOrientation _) = T 2 + T 6 - T 8 := by
  have hc : Braid.JonesEval.coeffs (1 + 1) (Braid.JonesEval.letters
      ([(0, true), (0, true), (0, true)] : List (Fin (1 + 1 - 1) × Bool))) =
      [1, 0, 0, 0, 1, 0, -1] := by
    decide +kernel
  have hs : Braid.JonesEval.degShift 1 (Braid.JonesEval.letters
      ([(0, true), (0, true), (0, true)] : List (Fin (1 + 1 - 1) × Bool))) = 2 := by
    decide +kernel
  refine (Braid.jones_closureDiagram_eq 1 _).trans ?_
  rw [hc, hs]
  simp only [Braid.JonesEval.toLaurent_cons, Braid.JonesEval.toLaurent_nil]
  norm_num
  ring

/-- The closure of the cube of the inverse of the generator on two strands, the left-handed
trefoil, has the Jones polynomial `-t⁻⁴ + t⁻³ + t⁻¹`. -/
theorem jones_closureDiagram_leftTrefoil :
    LinkPoly.jones
        (Braid.closureDiagram ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)))
        (Braid.closureOrientation _) = -T (-8) + T (-6) + T (-2) := by
  have hc : Braid.JonesEval.coeffs (1 + 1) (Braid.JonesEval.letters
      ([(0, false), (0, false), (0, false)] : List (Fin (1 + 1 - 1) × Bool))) =
      [0, 0, -1, 0, 1, 0, 0, 0, 1] := by
    decide +kernel
  have hs : Braid.JonesEval.degShift 1 (Braid.JonesEval.letters
      ([(0, false), (0, false), (0, false)] : List (Fin (1 + 1 - 1) × Bool))) = -10 := by
    decide +kernel
  refine (Braid.jones_closureDiagram_eq 1 _).trans ?_
  rw [hc, hs]
  simp only [Braid.JonesEval.toLaurent_cons, Braid.JonesEval.toLaurent_nil]
  norm_num
  ring

/-- `e^{ia} = cos a + i sin a` with real cosine and sine. -/
theorem exp_ofReal_mul_I (a : ℝ) :
    Complex.exp ((a : ℝ) * Complex.I) =
      ((Real.cos a : ℝ) : ℂ) + ((Real.sin a : ℝ) : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- At `k = 6` the Jones polynomial `t + t³ - t⁴` of the right-handed trefoil takes the value
`√3 i`. -/
theorem eval₂_sqrtUnit_six_trefoil :
    eval₂ (Int.castRingHom ℂ) (sqrtUnit 6) (T 2 + T 6 - T 8) = (Real.sqrt 3 : ℝ) * Complex.I := by
  have h2 : ((2 : ℤ) : ℝ) * (Real.pi / ((6 : ℕ) : ℝ)) = Real.pi / 3 := by push_cast; ring
  have h6 : ((6 : ℤ) : ℝ) * (Real.pi / ((6 : ℕ) : ℝ)) = Real.pi := by push_cast; ring
  have h8 : ((8 : ℤ) : ℝ) * (Real.pi / ((6 : ℕ) : ℝ)) = Real.pi / 3 + Real.pi := by push_cast; ring
  rw [map_sub, map_add, eval₂_sqrtUnit_T, eval₂_sqrtUnit_T, eval₂_sqrtUnit_T, h2, h6, h8,
    exp_ofReal_mul_I, exp_ofReal_mul_I, exp_ofReal_mul_I, Real.cos_add_pi, Real.sin_add_pi,
    Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  norm_num
  ring

/-- At `k = 6` the Jones polynomial `-t⁻⁴ + t⁻³ + t⁻¹` of the left-handed trefoil takes the value
`-√3 i`. -/
theorem eval₂_sqrtUnit_six_leftTrefoil :
    eval₂ (Int.castRingHom ℂ) (sqrtUnit 6) (-T (-8) + T (-6) + T (-2)) =
      -((Real.sqrt 3 : ℝ) * Complex.I) := by
  have h2 : ((-2 : ℤ) : ℝ) * (Real.pi / ((6 : ℕ) : ℝ)) = -(Real.pi / 3) := by push_cast; ring
  have h6 : ((-6 : ℤ) : ℝ) * (Real.pi / ((6 : ℕ) : ℝ)) = -Real.pi := by push_cast; ring
  have h8 : ((-8 : ℤ) : ℝ) * (Real.pi / ((6 : ℕ) : ℝ)) = -(Real.pi / 3 + Real.pi) := by
    push_cast; ring
  rw [map_add, map_add, map_neg, eval₂_sqrtUnit_T, eval₂_sqrtUnit_T, eval₂_sqrtUnit_T, h2, h6, h8,
    exp_ofReal_mul_I, exp_ofReal_mul_I, exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
    Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg, Real.cos_add_pi, Real.sin_add_pi,
    Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  norm_num
  ring

/-- At `k = 6` the Jones polynomial `-t ^ (1 / 2) - t ^ (5 / 2)` of the Hopf link with linking
number `1` takes the value `i`. -/
theorem eval₂_sqrtUnit_six_hopf :
    eval₂ (Int.castRingHom ℂ) (sqrtUnit 6) (-T 1 - T 5) = Complex.I := by
  have h1 : ((1 : ℤ) : ℝ) * (Real.pi / ((6 : ℕ) : ℝ)) = Real.pi / 6 := by push_cast; ring
  have h5 : ((5 : ℤ) : ℝ) * (Real.pi / ((6 : ℕ) : ℝ)) = Real.pi - Real.pi / 6 := by
    push_cast; ring
  rw [map_sub, map_neg, eval₂_sqrtUnit_T, eval₂_sqrtUnit_T, h1, h5,
    exp_ofReal_mul_I, exp_ofReal_mul_I, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast
  norm_num
  ring

/-- At `k = 6` the Jones polynomial `-t ^ (-5 / 2) - t ^ (-1 / 2)` of the Hopf link with linking
number `-1` takes the value `-i`. -/
theorem eval₂_sqrtUnit_six_hopf_reversed :
    eval₂ (Int.castRingHom ℂ) (sqrtUnit 6) (-T (-5) - T (-1)) = -Complex.I := by
  have h1 : ((-1 : ℤ) : ℝ) * (Real.pi / ((6 : ℕ) : ℝ)) = -(Real.pi / 6) := by push_cast; ring
  have h5 : ((-5 : ℤ) : ℝ) * (Real.pi / ((6 : ℕ) : ℝ)) = -(Real.pi - Real.pi / 6) := by
    push_cast; ring
  rw [map_sub, map_neg, eval₂_sqrtUnit_T, eval₂_sqrtUnit_T, h1, h5,
    exp_ofReal_mul_I, exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast
  norm_num
  ring

/-- The trace closure of the word without letters on `n + 1` strands, the unlink of `n + 1`
components, has the value `d ^ n`. -/
theorem eval₂_sqrtUnit_jones_closureDiagram_nil (k n : ℕ) :
    eval₂ (Int.castRingHom ℂ) (sqrtUnit k)
        (LinkPoly.jones (Braid.closureDiagram ([] : List (Fin (n + 1 - 1) × Bool)))
          (Braid.closureOrientation [])) = ((2 * Real.cos (Real.pi / k) : ℝ) : ℂ) ^ n := by
  rw [jones_closureDiagram_nil, Nat.add_sub_cancel, eval₂_sqrtUnit_unlink]

/-- The plat closure of the word without letters on `2(n + 1)` strands, the unlink of `n + 1`
components, has the value `d ^ n`, whatever its orientation. -/
theorem eval₂_sqrtUnit_jones_platClosure_nil (k n : ℕ)
    (o : (Braid.platClosure (n + 1) []).Orientation) :
    eval₂ (Int.castRingHom ℂ) (sqrtUnit k) (LinkPoly.jones (Braid.platClosure (n + 1) []) o) =
      ((2 * Real.cos (Real.pi / k) : ℝ) : ℂ) ^ n := by
  rw [jones_platClosure_nil, Nat.add_sub_cancel, eval₂_sqrtUnit_unlink]

/-- At `k = 6` the right-handed trefoil, the closure of the cube of the generator on two strands,
has the value `√3 i`. -/
theorem eval₂_sqrtUnit_six_jones_trefoil :
    eval₂ (Int.castRingHom ℂ) (sqrtUnit 6)
        (LinkPoly.jones
          (Braid.closureDiagram ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)))
          (Braid.closureOrientation _)) = (Real.sqrt 3 : ℝ) * Complex.I := by
  rw [jones_closureDiagram_trefoil, eval₂_sqrtUnit_six_trefoil]

/-- At `k = 6` the left-handed trefoil, the closure of the cube of the inverse of the generator
on two strands, has the value `-√3 i`. -/
theorem eval₂_sqrtUnit_six_jones_leftTrefoil :
    eval₂ (Int.castRingHom ℂ) (sqrtUnit 6)
        (LinkPoly.jones
          (Braid.closureDiagram
            ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)))
          (Braid.closureOrientation _)) = -((Real.sqrt 3 : ℝ) * Complex.I) := by
  rw [jones_closureDiagram_leftTrefoil, eval₂_sqrtUnit_six_leftTrefoil]

/-- For `k ≥ 3` the loop value `d = 2 cos(π/k)` is positive. -/
theorem two_mul_cos_pos {k : ℕ} (hk : 3 ≤ k) : 0 < 2 * Real.cos (Real.pi / k) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 < Real.pi / k := div_pos Real.pi_pos (by linarith)
  have h2 : Real.pi / k ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hk'
  have hc : 0 < Real.cos (Real.pi / k) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  linarith

/-- For `k ≥ 3` the number `sin(π/k)` is positive. -/
theorem sin_pi_div_pos {k : ℕ} (hk : 3 ≤ k) : 0 < Real.sin (Real.pi / k) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 < Real.pi / k := div_pos Real.pi_pos (by linarith)
  have h2 : Real.pi / k ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hk'
  exact Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos])

/-- The quotient of the plat window in closed form: for `k ≥ 3`, with `d = 2 cos(π/k)` and the
renormalisation `N = d ^ (2n) sin(π/k)` of the path model on `2n` strands,
`d ^ (3n) / N = d ^ n / sin(π/k)`. -/
theorem two_mul_cos_pow_div_normFactor {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    (2 * Real.cos (Real.pi / k)) ^ (3 * n) / JonesRep.normFactor k (2 * n) =
      (2 * Real.cos (Real.pi / k)) ^ n / Real.sin (Real.pi / k) := by
  have hd : (2 * Real.cos (Real.pi / k)) ^ (2 * n) ≠ 0 := pow_ne_zero _ (two_mul_cos_pos hk).ne'
  have hs : Real.sin (Real.pi / k) ≠ 0 := (sin_pi_div_pos hk).ne'
  rw [JonesRep.normFactor_eq, show 3 * n = n + 2 * n by ring, pow_add]
  field_simp

/-- At `k = 6` the loop value is `√3` and `sin(π/6) = 1/2`. -/
theorem two_mul_cos_six :
    2 * Real.cos (Real.pi / ((6 : ℕ) : ℝ)) = Real.sqrt 3 ∧
      Real.sin (Real.pi / ((6 : ℕ) : ℝ)) = 1 / 2 := by
  rw [show Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 6 by push_cast; ring, Real.cos_pi_div_six,
    Real.sin_pi_div_six]
  exact ⟨by ring, rfl⟩

/-- At `k = 4` the loop value is `√2` and `sin(π/4) = √2 / 2`. -/
theorem two_mul_cos_four :
    2 * Real.cos (Real.pi / ((4 : ℕ) : ℝ)) = Real.sqrt 2 ∧
      Real.sin (Real.pi / ((4 : ℕ) : ℝ)) = Real.sqrt 2 / 2 := by
  rw [show Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 4 by push_cast; ring, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  exact ⟨by ring, rfl⟩

end JonesApproximation
