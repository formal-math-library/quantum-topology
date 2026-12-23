import Canon.Lemmas.ColoredJones.TrefoilCyclotomic
import Canon.Lemmas.HomogeneousBraid.TwoVariable
import Canon.Lemmas.RingTheory.PowerSeries.ExpExpansion

/-!
# The large colour expansion of the trefoil in first order

The coloured Jones polynomials of the trefoil satisfy a recurrence in the colour. It turns into an
equation between a series in `θ` and `ħ` that has them as its values and its translate
`θ ↦ θ + ħ`, and this equation determines the series order by order in `ħ`.

* `HomogeneousBraid.shiftColour_of_trefoil`: the equation.
* `HomogeneousBraid.coeff_one_mul_pow_of_trefoil`: the coefficient of `ħ` is `(D² - 1) / D³`, where
  `1 / D` is the constant term.

Lemma-level file: no notion of the library is defined here.
-/

namespace HomogeneousBraid

open PowerSeries ColoredJones

/-- The exponential law for the underlying series. -/
theorem coe_expUnitB_add (a b : ℚ) : ((expUnitB (a + b) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
    (expUnitB a : (PowerSeries ℚ)ˣ) * (expUnitB b : (PowerSeries ℚ)ˣ) := by
  rw [expUnit_add, Units.val_mul]

/-- The derivative of `e ^ (a θ)`. -/
theorem derivative_expUnitB (a : ℚ) :
    derivative ℚ ((expUnitB a : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
      C a * ((expUnitB a : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
  ext i
  rw [coeff_derivative, coeff_C_mul, coeff_coe_expUnit, coeff_coe_expUnit, Nat.factorial_succ,
    pow_succ]
  have h : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h' : (i + 1 : ℚ) ≠ 0 := by exact_mod_cast i.succ_ne_zero
  push_cast
  field_simp

/-- The series `e ^ (a θ + d ħ)`. -/
noncomputable def expPower (a d : ℚ) : PowerSeries (PowerSeries ℚ) :=
  C ((expUnitB a : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * qPower d

/-- The value of `e ^ (a θ + d ħ)` at `θ = n ħ`. -/
theorem evalColour_expPower (n a d : ℚ) :
    evalColour n (expPower a d) = ((expUnitB (n * a + d) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
  rw [expPower, map_mul, evalColour_C, evalColour_qPower, coe_expUnitB_add, coe_expUnit,
    coe_expUnit, rescale_rescale, mul_comm a n, coe_expUnit]

/-- The constant term of `e ^ (a θ + d ħ)` in `ħ`. -/
theorem coeff_zero_expPower (a d : ℚ) :
    coeff 0 (expPower a d) = ((expUnitB a : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
  rw [expPower, coeff_C_mul, qPower, PowerSeries.coeff_map, coeff_coe_expUnit]
  simp

/-- The coefficient of `ħ` in `e ^ (a θ + d ħ)`. -/
theorem coeff_one_expPower (a d : ℚ) :
    coeff 1 (expPower a d) = C d * ((expUnitB a : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
  rw [expPower, coeff_C_mul, qPower, PowerSeries.coeff_map, coeff_coe_expUnit]
  simp [mul_comm]

variable {W : PowerSeries (PowerSeries ℚ)}

/-- The equation between a series with the coloured Jones polynomials of the trefoil as its values
and its translate. -/
theorem shiftColour_of_trefoil (hW : ∀ N : ℕ, 1 ≤ N → LaurentPolynomial.expExpansion (-1 / 4)
      (normalized N 2 [(0, true), (0, true), (0, true)]) = evalColour N W) :
    (expPower (-1 / 2) (-1 / 2) - expPower (1 / 2) (1 / 2)) * shiftColour 1 W +
      (expPower (-7 / 2) (-3 / 2) - expPower (-5 / 2) (-3 / 2)) * W -
      (expPower (-5 / 2) (-1 / 2) - expPower (-1 / 2) (1 / 2)) = 0 := by
  refine eq_zero_of_forall_evalColour _ (N₀ := 1) fun n hn => ?_
  have h := congrArg (LaurentPolynomial.expExpansion (-1 / 4))
    (brace_mul_normalized_rightTrefoil_succ n)
  simp only [map_add, map_mul, map_sub, brace, LaurentPolynomial.expExpansion_T_eq_expUnit,
    hW n hn, hW (n + 1) (by omega)] at h
  simp only [map_add, map_mul, map_sub, evalColour_expPower, evalColour_shiftColour]
  have key : ∀ a b c : ℚ, a + b = c → ((expUnitB a : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
      ((expUnitB b : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = (expUnitB c : (PowerSeries ℚ)ˣ) := by
    rintro a b _ rfl
    rw [coe_expUnitB_add]
  push_cast at h
  rw [mul_sub, key _ _ (n * (-5 / 2) + -1 / 2 : ℚ) (by ring),
    key _ _ (n * (-1 / 2) + 1 / 2 : ℚ) (by ring), ← mul_assoc, mul_sub (expUnitB _ : PowerSeries ℚ),
    key _ _ (n * (-7 / 2) + -3 / 2 : ℚ) (by ring), key _ _ (n * (-5 / 2) + -3 / 2 : ℚ) (by ring),
    show (2 * ((n : ℚ) + 1) * (-1 / 4)) = n * (-1 / 2) + -1 / 2 by ring,
    show (-(2 * ((n : ℚ) + 1)) * (-1 / 4)) = n * (1 / 2) + 1 / 2 by ring] at h
  linear_combination h

/-- **The first order for the trefoil.** If the constant term in `ħ` is `1 / D` with
`D = e ^ θ - 1 + e ^ (-θ)`, the coefficient of `ħ` is `(D² - 1) / D³`. -/
theorem coeff_one_mul_pow_of_trefoil {D : PowerSeries ℚ}
    (hD : D = ((expUnitB 1 : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) - 1 +
      (expUnitB (-1) : (PowerSeries ℚ)ˣ))
    (h0 : coeff 0 W * D = 1)
    (hW : ∀ N : ℕ, 1 ≤ N → LaurentPolynomial.expExpansion (-1 / 4)
      (normalized N 2 [(0, true), (0, true), (0, true)]) = evalColour N W) :
    coeff 1 W * D ^ 3 = D ^ 2 - 1 := by
  have s0 : coeff 0 (shiftColour 1 W) = coeff 0 W := by simp [shiftColour]
  have s1 : coeff 1 (shiftColour 1 W) = coeff 1 W + derivative ℚ (coeff 0 W) := by
    simp [shiftColour, Finset.sum_range_succ]
  have h1 := congrArg (coeff 1) (shiftColour_of_trefoil hW)
  simp only [map_sub, map_add, map_zero, coeff_mul, Finset.Nat.antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.map_singleton, Finset.sum_cons, Finset.sum_singleton,
    Function.Embedding.prodMap, Function.Embedding.coeFn_mk, Prod.map, Function.Embedding.refl_apply,
    s0, s1, coeff_zero_expPower, coeff_one_expPower, Nat.succ_eq_add_one, zero_add] at h1
  set y : PowerSeries ℚ := ((expUnitB (1 / 2) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) with hy
  set z : PowerSeries ℚ := ((expUnitB (-1 / 2) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) with hz
  have hyz : y * z = 1 := by
    rw [hy, hz, ← coe_expUnitB_add, show (1 / 2 : ℚ) + -1 / 2 = 0 by norm_num, coe_expUnit,
      rescale_zero]
    simp
  have e2 : ((expUnitB 1 : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = y ^ 2 := by
    rw [show (1 : ℚ) = 1 / 2 + 1 / 2 by norm_num, coe_expUnitB_add, sq]
  have e2' : ((expUnitB (-1) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = z ^ 2 := by
    rw [show (-1 : ℚ) = -1 / 2 + -1 / 2 by norm_num, coe_expUnitB_add, sq]
  have e5 : ((expUnitB (-5 / 2) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = z ^ 5 := by
    rw [show (-5 / 2 : ℚ) = -1 + -1 + -1 / 2 by norm_num, coe_expUnitB_add, coe_expUnitB_add, e2']
    ring
  have e7 : ((expUnitB (-7 / 2) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = z ^ 7 := by
    rw [show (-7 / 2 : ℚ) = -5 / 2 + -1 by norm_num, coe_expUnitB_add, e5, e2']
    ring
  have hd : derivative ℚ (coeff 0 W) * D + coeff 0 W * (y ^ 2 - z ^ 2) = 0 := by
    have := congrArg (derivative ℚ) h0
    rw [hD, Derivation.leibniz, map_add, map_sub, derivative_expUnitB, derivative_expUnitB, e2,
      e2'] at this
    simp only [map_one, map_neg, Derivation.map_one_eq_zero, smul_eq_mul] at this
    rw [hD, e2, e2']
    linear_combination this
  rw [e5, e7] at h1
  rw [e2, e2'] at hD
  generalize derivative ℚ (coeff 0 W) = v at h1 hd
  generalize coeff 0 W = w at h1 hd h0
  have c1 : (C (1 / 2 : ℚ) : PowerSeries ℚ) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul]
    norm_num
  have c2 : (C (-1 / 2 : ℚ) : PowerSeries ℚ) = -C (1 / 2 : ℚ) := by
    rw [← map_neg]
    norm_num
  have c3 : (C (-3 / 2 : ℚ) : PowerSeries ℚ) = -3 * C (1 / 2 : ℚ) := by
    rw [← map_ofNat C 3, ← map_neg, ← map_mul]
    norm_num
  rw [c2, c3] at h1
  have h2 : 2 * ((z - y) * (coeff 1 W + v)) - (z + y) * w + 2 * (z ^ 7 - z ^ 5) * coeff 1 W -
      3 * (z ^ 7 - z ^ 5) * w + (z ^ 5 + z) = 0 := by
    linear_combination 2 * h1 + ((z + y) * w + 3 * (z ^ 7 - z ^ 5) * w - (z ^ 5 + z)) * c1
  have h3 : 2 * ((z - y + z ^ 7 - z ^ 5) * (coeff 1 W * D ^ 3 - (D ^ 2 - 1))) = 0 := by
    rw [hD] at h0 hd ⊢
    linear_combination (y ^ 2 - 1 + z ^ 2) ^ 3 * h2 -
      2 * (z - y) * (y ^ 2 - 1 + z ^ 2) ^ 2 * hd +
      (2 * (z - y) * (y ^ 2 - z ^ 2) * (y ^ 2 - 1 + z ^ 2) +
        (z + y + 3 * (z ^ 7 - z ^ 5)) * (y ^ 2 - 1 + z ^ 2) ^ 2) * h0 +
      (-2 * z - z ^ 3 + 2 * z ^ 5 - z ^ 7 - y + 6 * y * z ^ 2 - 6 * y * z ^ 4 + 2 * y * z ^ 6 -
        y * z ^ 8 + 2 * y ^ 2 * z + 2 * y ^ 2 * z ^ 3 - 2 * y ^ 2 * z ^ 5 + 4 * y ^ 3 -
        4 * y ^ 3 * z ^ 2 + 2 * y ^ 3 * z ^ 4 - 2 * y ^ 3 * z ^ 6 - y ^ 4 * z ^ 3 - y ^ 5 -
        y ^ 5 * z ^ 4) * hyz
  have h4 : z - y + z ^ 7 - z ^ 5 ≠ 0 := by
    intro h
    have := congrArg (coeff 1) h
    rw [← e5, ← e7] at this
    simp [hy, hz, coeff_coe_expUnit] at this
    norm_num at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left fun h => by
    simp [h] at c1)).resolve_left h4)

end HomogeneousBraid
