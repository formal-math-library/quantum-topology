import Canon.KhovanovRozansky.Potential
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Identities between the polynomials of the Khovanov–Rozansky factorizations

The defining equations of the polynomials `π`, `g`, `u₁`, `u₂` and of the quotient entering the
maps `χ₀`, `χ₁`, their compatibility with ring homomorphisms, and the matrix identities that make
the two resolutions of a crossing factorizations and `χ₀`, `χ₁` homomorphisms between them.
-/

namespace KhovanovRozansky

variable {A B : Type*} [CommRing A] [CommRing B]

/-! ### Compatibility of `Polynomial.evalSubFactor` with ring homomorphisms -/

/-- The recursion defining the quotient of `x ^ i - y ^ i` by `x - y`. -/
theorem powSubPowFactor_add_two (x y : A) (k : ℕ) :
    (Polynomial.powSubPowFactor x y (k + 2)).val
      = (Polynomial.powSubPowFactor x y (k + 1)).val * x + y ^ (k + 1) :=
  rfl

/-- A ring homomorphism carries the quotient of `x ^ i - y ^ i` by `x - y` to the quotient formed
for the images. -/
theorem map_powSubPowFactor (φ : A →+* B) (x y : A) (i : ℕ) :
    φ (Polynomial.powSubPowFactor x y i).val = (Polynomial.powSubPowFactor (φ x) (φ y) i).val := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i with
    | 0 => simp [Polynomial.powSubPowFactor]
    | 1 => simp [Polynomial.powSubPowFactor]
    | k + 2 =>
      rw [powSubPowFactor_add_two, powSubPowFactor_add_two, map_add, map_mul, map_pow,
        ih (k + 1) (by omega)]

/-- The quotient of `f(x) - f(y)` by `x - y` as a sum over the coefficients of `f`. -/
theorem evalSubFactor_val (f : Polynomial A) (x y : A) :
    (Polynomial.evalSubFactor f x y).val
      = f.sum fun i r => r * (Polynomial.powSubPowFactor x y i).val :=
  rfl

/-- A ring homomorphism carries the quotient of `f(x) - f(y)` by `x - y` to the quotient formed
for the image of the polynomial and the images of the two places. -/
theorem map_evalSubFactor (φ : A →+* B) (f : Polynomial A) (x y : A) :
    φ (Polynomial.evalSubFactor f x y).val
      = (Polynomial.evalSubFactor (f.map φ) (φ x) (φ y)).val := by
  rw [evalSubFactor_val, evalSubFactor_val,
    Polynomial.sum_over_range' f (by simp) (f.natDegree + 1) (Nat.lt_succ_self _),
    Polynomial.sum_over_range' (f.map φ) (by simp) (f.natDegree + 1)
      (Nat.lt_succ_of_le Polynomial.natDegree_map_le), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_powSubPowFactor, Polynomial.coeff_map]

/-! ### The polynomial `π` -/

/-- The defining equation of `π`: `π(x, y) (x - y) = xⁿ⁺¹ - yⁿ⁺¹`. -/
theorem arcPoly_mul_sub (n : ℕ) (x y : A) :
    arcPoly n x y * (x - y) = x ^ (n + 1) - y ^ (n + 1) := by
  unfold arcPoly
  have := Commute.geom_sum₂_mul (Commute.all x y) (n + 1)
  simpa using this

/-- The polynomial `π` commutes with ring homomorphisms. -/
theorem map_arcPoly (φ : A →+* B) (n : ℕ) (x y : A) :
    φ (arcPoly n x y) = arcPoly n (φ x) (φ y) := by
  simp [arcPoly]

/-! ### The polynomial `g` -/

/-- The Dickson polynomial of the first kind with parameter `x y`, at `x + y`, is the power sum
of `x` and `y`. -/
theorem dickson_eval_add_mul (x y : A) (m : ℕ) :
    (Polynomial.dickson 1 (x * y) m).eval (x + y) = x ^ m + y ^ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 =>
      simp only [Polynomial.dickson_zero, pow_zero]
      norm_num
    | 1 => simp [Polynomial.dickson_one]
    | m + 2 =>
      rw [Polynomial.dickson_add_two]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      ring

/-- The defining equation of `g`: `g(x + y, x y) = xⁿ⁺¹ + yⁿ⁺¹`. -/
theorem powerSumPoly_add_mul (n : ℕ) (x y : A) :
    powerSumPoly n (x + y) (x * y) = x ^ (n + 1) + y ^ (n + 1) :=
  dickson_eval_add_mul x y (n + 1)

/-- The polynomial `g` commutes with ring homomorphisms. -/
theorem map_powerSumPoly (φ : A →+* B) (n : ℕ) (s₁ s₂ : A) :
    φ (powerSumPoly n s₁ s₂) = powerSumPoly n (φ s₁) (φ s₂) := by
  unfold powerSumPoly
  rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, Polynomial.map_dickson]

/-- The value at `a` of `g(T, c)`, a polynomial in `T`. -/
theorem eval_powerSumPoly_X_C (n : ℕ) (a c : A) :
    (powerSumPoly n Polynomial.X (Polynomial.C c)).eval a = powerSumPoly n a c := by
  have := map_powerSumPoly (Polynomial.evalRingHom a) n Polynomial.X (Polynomial.C c)
  simpa using this

/-- The value at `c` of `g(a, T)`, a polynomial in `T`. -/
theorem eval_powerSumPoly_C_X (n : ℕ) (a c : A) :
    (powerSumPoly n (Polynomial.C a) Polynomial.X).eval c = powerSumPoly n a c := by
  have := map_powerSumPoly (Polynomial.evalRingHom c) n (Polynomial.C a) Polynomial.X
  simpa using this

/-- A ring homomorphism, applied to the coefficients of the polynomial `g(T, c)` in `T`, gives
the polynomial `g(T, φ c)`. -/
theorem map_powerSumPoly_X_C (φ : A →+* B) (n : ℕ) (c : A) :
    (powerSumPoly n Polynomial.X (Polynomial.C c)).map φ
      = powerSumPoly n Polynomial.X (Polynomial.C (φ c)) := by
  have h := map_powerSumPoly (Polynomial.mapRingHom φ) n Polynomial.X (Polynomial.C c)
  simpa only [Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.map_C] using h

/-- A ring homomorphism, applied to the coefficients of the polynomial `g(a, T)` in `T`, gives
the polynomial `g(φ a, T)`. -/
theorem map_powerSumPoly_C_X (φ : A →+* B) (n : ℕ) (a : A) :
    (powerSumPoly n (Polynomial.C a) Polynomial.X).map φ
      = powerSumPoly n (Polynomial.C (φ a)) Polynomial.X := by
  have h := map_powerSumPoly (Polynomial.mapRingHom φ) n (Polynomial.C a) Polynomial.X
  simpa only [Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.map_C] using h

/-! ### The polynomials `u₁` and `u₂` -/

/-- The defining equation of `u₁`. -/
theorem wideEdgeU₁_mul (n : ℕ) (x₁ x₂ x₃ x₄ : A) :
    wideEdgeU₁ n x₁ x₂ x₃ x₄ * (x₁ + x₂ - (x₃ + x₄))
      = powerSumPoly n (x₁ + x₂) (x₁ * x₂) - powerSumPoly n (x₃ + x₄) (x₁ * x₂) := by
  unfold wideEdgeU₁
  rw [← (Polynomial.evalSubFactor _ _ _).2, eval_powerSumPoly_X_C, eval_powerSumPoly_X_C]

/-- The defining equation of `u₂`. -/
theorem wideEdgeU₂_mul (n : ℕ) (x₁ x₂ x₃ x₄ : A) :
    wideEdgeU₂ n x₁ x₂ x₃ x₄ * (x₁ * x₂ - x₃ * x₄)
      = powerSumPoly n (x₃ + x₄) (x₁ * x₂) - powerSumPoly n (x₃ + x₄) (x₃ * x₄) := by
  unfold wideEdgeU₂
  rw [← (Polynomial.evalSubFactor _ _ _).2, eval_powerSumPoly_C_X, eval_powerSumPoly_C_X]

/-- The potential of a wide edge: `u₁ (x₁ + x₂ - x₃ - x₄) + u₂ (x₁ x₂ - x₃ x₄)` is
`x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - x₃ⁿ⁺¹ - x₄ⁿ⁺¹`. -/
theorem wideEdge_potential (n : ℕ) (x₁ x₂ x₃ x₄ : A) :
    wideEdgeU₁ n x₁ x₂ x₃ x₄ * (x₁ + x₂ - x₃ - x₄) + wideEdgeU₂ n x₁ x₂ x₃ x₄ * (x₁ * x₂ - x₃ * x₄)
      = x₁ ^ (n + 1) + x₂ ^ (n + 1) - x₃ ^ (n + 1) - x₄ ^ (n + 1) := by
  have h1 := wideEdgeU₁_mul n x₁ x₂ x₃ x₄
  have h2 := wideEdgeU₂_mul n x₁ x₂ x₃ x₄
  have h3 := powerSumPoly_add_mul n x₁ x₂
  have h4 := powerSumPoly_add_mul n x₃ x₄
  linear_combination h1 + h2 + h3 - h4

/-- The polynomial `u₁` commutes with ring homomorphisms. -/
theorem map_wideEdgeU₁ (φ : A →+* B) (n : ℕ) (x₁ x₂ x₃ x₄ : A) :
    φ (wideEdgeU₁ n x₁ x₂ x₃ x₄) = wideEdgeU₁ n (φ x₁) (φ x₂) (φ x₃) (φ x₄) := by
  unfold wideEdgeU₁
  rw [map_evalSubFactor, map_powerSumPoly_X_C, map_add, map_add, map_mul]

/-- The polynomial `u₂` commutes with ring homomorphisms. -/
theorem map_wideEdgeU₂ (φ : A →+* B) (n : ℕ) (x₁ x₂ x₃ x₄ : A) :
    φ (wideEdgeU₂ n x₁ x₂ x₃ x₄) = wideEdgeU₂ n (φ x₁) (φ x₂) (φ x₃) (φ x₄) := by
  unfold wideEdgeU₂
  rw [map_evalSubFactor, map_powerSumPoly_C_X, map_add, map_mul, map_mul]

/-! ### The quotient entering the maps `χ₀` and `χ₁` -/

/-- The value at `a` of `u₁`, formed for four polynomials in one variable. -/
theorem eval_wideEdgeU₁ (n : ℕ) (a : A) (p₁ p₂ p₃ p₄ : Polynomial A) :
    (wideEdgeU₁ n p₁ p₂ p₃ p₄).eval a
      = wideEdgeU₁ n (p₁.eval a) (p₂.eval a) (p₃.eval a) (p₄.eval a) :=
  map_wideEdgeU₁ (Polynomial.evalRingHom a) n p₁ p₂ p₃ p₄

/-- The value at `a` of `u₂`, formed for four polynomials in one variable. -/
theorem eval_wideEdgeU₂ (n : ℕ) (a : A) (p₁ p₂ p₃ p₄ : Polynomial A) :
    (wideEdgeU₂ n p₁ p₂ p₃ p₄).eval a
      = wideEdgeU₂ n (p₁.eval a) (p₂.eval a) (p₃.eval a) (p₄.eval a) :=
  map_wideEdgeU₂ (Polynomial.evalRingHom a) n p₁ p₂ p₃ p₄

/-- The quotient entering `χ₀` and `χ₁` commutes with ring homomorphisms. -/
theorem map_crossingQuot (φ : A →+* B) (n : ℕ) (x₁ x₂ x₃ x₄ : A) :
    φ (crossingQuot n x₁ x₂ x₃ x₄) = crossingQuot n (φ x₁) (φ x₂) (φ x₃) (φ x₄) := by
  unfold crossingQuot
  rw [map_evalSubFactor]
  have h1 := map_wideEdgeU₁ (Polynomial.mapRingHom φ) n Polynomial.X (Polynomial.C x₂)
    (Polynomial.C x₃) (Polynomial.C x₄)
  have h2 := map_wideEdgeU₂ (Polynomial.mapRingHom φ) n Polynomial.X (Polynomial.C x₂)
    (Polynomial.C x₃) (Polynomial.C x₄)
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.map_C] at h1 h2
  rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, h1, h2,
    Polynomial.map_C, map_arcPoly]

/-- The numerator `u₁ + x₁ u₂ - π(x₂, x₃)` vanishes at `x₁ = x₄`, for three variables of a
polynomial ring over the integers: there `x₂ - x₃` may be cancelled. -/
theorem crossing_key_generic (n : ℕ) :
    wideEdgeU₁ n (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) (MvPolynomial.X 0) (MvPolynomial.X 1)
        (MvPolynomial.X 2)
      + MvPolynomial.X 2 * wideEdgeU₂ n (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ)
        (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
      = arcPoly n (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) (MvPolynomial.X 1) := by
  have hne : (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 3) ℤ) ≠ 0 := by
    intro h
    have h' := sub_eq_zero.mp h
    have := MvPolynomial.X_injective h'
    exact absurd this (by decide)
  apply mul_right_cancel₀ hne
  have h1 := wideEdgeU₁_mul n (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) (MvPolynomial.X 0)
    (MvPolynomial.X 1) (MvPolynomial.X 2)
  have h2 := wideEdgeU₂_mul n (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) (MvPolynomial.X 0)
    (MvPolynomial.X 1) (MvPolynomial.X 2)
  have h3 := powerSumPoly_add_mul n (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) (MvPolynomial.X 0)
  have h4 := powerSumPoly_add_mul n (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℤ) (MvPolynomial.X 2)
  have h5 := arcPoly_mul_sub n (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) (MvPolynomial.X 1)
  linear_combination h1 + h2 + h3 - h4 - h5

/-- At `x₁ = x₄` the numerator `u₁ + x₁ u₂ - π(x₂, x₃)` vanishes. -/
theorem crossing_key (n : ℕ) (x₂ x₃ x₄ : A) :
    wideEdgeU₁ n x₄ x₂ x₃ x₄ + x₄ * wideEdgeU₂ n x₄ x₂ x₃ x₄ = arcPoly n x₂ x₃ := by
  obtain ⟨φ, h0, h1, h2⟩ : ∃ φ : MvPolynomial (Fin 3) ℤ →+* A,
      φ (MvPolynomial.X 0) = x₂ ∧ φ (MvPolynomial.X 1) = x₃ ∧ φ (MvPolynomial.X 2) = x₄ :=
    ⟨MvPolynomial.eval₂Hom (Int.castRingHom A) ![x₂, x₃, x₄], by simp, by simp, by simp⟩
  have h := congrArg φ (crossing_key_generic n)
  rwa [map_add, map_mul, map_wideEdgeU₁, map_wideEdgeU₂, map_arcPoly, h0, h1, h2] at h

/-- The defining equation of the quotient entering `χ₀` and `χ₁`. -/
theorem crossingQuot_mul_sub (n : ℕ) (x₁ x₂ x₃ x₄ : A) :
    crossingQuot n x₁ x₂ x₃ x₄ * (x₁ - x₄)
      = wideEdgeU₁ n x₁ x₂ x₃ x₄ + x₁ * wideEdgeU₂ n x₁ x₂ x₃ x₄ - arcPoly n x₂ x₃ := by
  unfold crossingQuot
  rw [← (Polynomial.evalSubFactor _ _ _).2]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, eval_wideEdgeU₁, eval_wideEdgeU₂]
  have := crossing_key n x₂ x₃ x₄
  linear_combination (-1 : A) * this


/-- The relation `π(x₁, x₄) = u₁ + x₃ u₂ + q (x₂ - x₃)` for four variables of a polynomial ring
over the integers: there `x₁ - x₄` may be cancelled. -/
theorem arcPoly_eq_generic (n : ℕ) :
    arcPoly n (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) (MvPolynomial.X 3)
      = wideEdgeU₁ n (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) (MvPolynomial.X 1)
          (MvPolynomial.X 2) (MvPolynomial.X 3)
        + MvPolynomial.X 2 * wideEdgeU₂ n (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ)
          (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)
        + crossingQuot n (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) (MvPolynomial.X 1)
          (MvPolynomial.X 2) (MvPolynomial.X 3) * (MvPolynomial.X 1 - MvPolynomial.X 2) := by
  have hne : (MvPolynomial.X 0 - MvPolynomial.X 3 : MvPolynomial (Fin 4) ℤ) ≠ 0 := by
    intro h
    have h' := sub_eq_zero.mp h
    have := MvPolynomial.X_injective h'
    exact absurd this (by decide)
  apply mul_right_cancel₀ hne
  have h1 := arcPoly_mul_sub n (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) (MvPolynomial.X 3)
  have h2 := arcPoly_mul_sub n (MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) (MvPolynomial.X 2)
  have h3 := wideEdge_potential n (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) (MvPolynomial.X 1)
    (MvPolynomial.X 2) (MvPolynomial.X 3)
  have h4 := crossingQuot_mul_sub n (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) (MvPolynomial.X 1)
    (MvPolynomial.X 2) (MvPolynomial.X 3)
  linear_combination h1 + h2 - h3 - (MvPolynomial.X 1 - MvPolynomial.X 2) * h4

/-- The second relation between `π`, `u₁`, `u₂` and the quotient:
`π(x₁, x₄) = u₁ + x₃ u₂ + q (x₂ - x₃)`. -/
theorem arcPoly_eq_add_crossingQuot (n : ℕ) (x₁ x₂ x₃ x₄ : A) :
    arcPoly n x₁ x₄ = wideEdgeU₁ n x₁ x₂ x₃ x₄ + x₃ * wideEdgeU₂ n x₁ x₂ x₃ x₄
      + crossingQuot n x₁ x₂ x₃ x₄ * (x₂ - x₃) := by
  obtain ⟨φ, h0, h1, h2, h3⟩ : ∃ φ : MvPolynomial (Fin 4) ℤ →+* A,
      φ (MvPolynomial.X 0) = x₁ ∧ φ (MvPolynomial.X 1) = x₂ ∧ φ (MvPolynomial.X 2) = x₃
        ∧ φ (MvPolynomial.X 3) = x₄ :=
    ⟨MvPolynomial.eval₂Hom (Int.castRingHom A) ![x₁, x₂, x₃, x₄], by simp, by simp, by simp,
      by simp⟩
  have h := congrArg φ (arcPoly_eq_generic n)
  rwa [map_add, map_add, map_mul, map_mul, map_sub, map_wideEdgeU₁, map_wideEdgeU₂,
    map_crossingQuot, map_arcPoly, h0, h1, h2, h3] at h

/-- The other form of the first relation: `π(x₂, x₃) = u₁ + x₁ u₂ - q (x₁ - x₄)`. -/
theorem arcPoly_eq_sub_crossingQuot (n : ℕ) (x₁ x₂ x₃ x₄ : A) :
    arcPoly n x₂ x₃ = wideEdgeU₁ n x₁ x₂ x₃ x₄ + x₁ * wideEdgeU₂ n x₁ x₂ x₃ x₄
      - crossingQuot n x₁ x₂ x₃ x₄ * (x₁ - x₄) := by
  rw [crossingQuot_mul_sub]
  ring

/-! ### The matrices of the resolutions and of `χ₀`, `χ₁` -/

section matrices

variable (n : ℕ) (x₁ x₂ x₃ x₄ : A)

/-- The matrices of the resolution `Γ⁰` form a factorization of
`x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - x₃ⁿ⁺¹ - x₄ⁿ⁺¹`: the product of the second with the first. -/
theorem resolutionZeroMatrices_snd_mul_fst :
    (resolutionZeroMatrices n x₁ x₂ x₃ x₄).2 * (resolutionZeroMatrices n x₁ x₂ x₃ x₄).1
      = (x₁ ^ (n + 1) + x₂ ^ (n + 1) - x₃ ^ (n + 1) - x₄ ^ (n + 1)) • (1 : Matrix (Fin 2) (Fin 2) A) := by
  have h1 := arcPoly_mul_sub n x₁ x₄
  have h2 := arcPoly_mul_sub n x₂ x₃
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [resolutionZeroMatrices, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination h1 + h2
  · ring
  · ring
  · linear_combination h1 + h2

/-- The matrices of the resolution `Γ⁰` form a factorization: the product of the first with the
second. -/
theorem resolutionZeroMatrices_fst_mul_snd :
    (resolutionZeroMatrices n x₁ x₂ x₃ x₄).1 * (resolutionZeroMatrices n x₁ x₂ x₃ x₄).2
      = (x₁ ^ (n + 1) + x₂ ^ (n + 1) - x₃ ^ (n + 1) - x₄ ^ (n + 1)) • (1 : Matrix (Fin 2) (Fin 2) A) := by
  have h1 := arcPoly_mul_sub n x₁ x₄
  have h2 := arcPoly_mul_sub n x₂ x₃
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [resolutionZeroMatrices, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination h1 + h2
  · ring
  · ring
  · linear_combination h1 + h2

/-- The matrices of the resolution `Γ¹` form a factorization of
`x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - x₃ⁿ⁺¹ - x₄ⁿ⁺¹`: the product of the second with the first. -/
theorem resolutionOneMatrices_snd_mul_fst :
    (resolutionOneMatrices n x₁ x₂ x₃ x₄).2 * (resolutionOneMatrices n x₁ x₂ x₃ x₄).1
      = (x₁ ^ (n + 1) + x₂ ^ (n + 1) - x₃ ^ (n + 1) - x₄ ^ (n + 1)) • (1 : Matrix (Fin 2) (Fin 2) A) := by
  have h := wideEdge_potential n x₁ x₂ x₃ x₄
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [resolutionOneMatrices, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination h
  · ring
  · ring
  · linear_combination h

/-- The matrices of the resolution `Γ¹` form a factorization: the product of the first with the
second. -/
theorem resolutionOneMatrices_fst_mul_snd :
    (resolutionOneMatrices n x₁ x₂ x₃ x₄).1 * (resolutionOneMatrices n x₁ x₂ x₃ x₄).2
      = (x₁ ^ (n + 1) + x₂ ^ (n + 1) - x₃ ^ (n + 1) - x₄ ^ (n + 1)) • (1 : Matrix (Fin 2) (Fin 2) A) := by
  have h := wideEdge_potential n x₁ x₂ x₃ x₄
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [resolutionOneMatrices, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination h
  · ring
  · ring
  · linear_combination h

variable (μ l : ℤ)

/-- `χ₀` commutes with the differentials: on the even parts. -/
theorem chiZeroMatrices_snd_mul :
    (chiZeroMatrices n μ x₁ x₂ x₃ x₄).2 * (resolutionZeroMatrices n x₁ x₂ x₃ x₄).1
      = (resolutionOneMatrices n x₁ x₂ x₃ x₄).1 * (chiZeroMatrices n μ x₁ x₂ x₃ x₄).1 := by
  have h1 := arcPoly_eq_add_crossingQuot n x₁ x₂ x₃ x₄
  have h2 := arcPoly_eq_sub_crossingQuot n x₁ x₂ x₃ x₄
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chiZeroMatrices, resolutionZeroMatrices, resolutionOneMatrices, Matrix.mul_apply,
      Fin.sum_univ_two]
  · rw [h1, h2]; ring
  · ring
  · rw [h1, h2]; ring
  · ring

/-- `χ₀` commutes with the differentials: on the odd parts. -/
theorem chiZeroMatrices_fst_mul :
    (chiZeroMatrices n μ x₁ x₂ x₃ x₄).1 * (resolutionZeroMatrices n x₁ x₂ x₃ x₄).2
      = (resolutionOneMatrices n x₁ x₂ x₃ x₄).2 * (chiZeroMatrices n μ x₁ x₂ x₃ x₄).2 := by
  have h1 := arcPoly_eq_add_crossingQuot n x₁ x₂ x₃ x₄
  have h2 := arcPoly_eq_sub_crossingQuot n x₁ x₂ x₃ x₄
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chiZeroMatrices, resolutionZeroMatrices, resolutionOneMatrices, Matrix.mul_apply,
      Fin.sum_univ_two]
  · ring
  · ring
  · rw [h2]; ring
  · rw [h1]; ring

/-- `χ₁` commutes with the differentials: on the even parts. -/
theorem chiOneMatrices_snd_mul :
    (chiOneMatrices n l x₁ x₂ x₃ x₄).2 * (resolutionOneMatrices n x₁ x₂ x₃ x₄).1
      = (resolutionZeroMatrices n x₁ x₂ x₃ x₄).1 * (chiOneMatrices n l x₁ x₂ x₃ x₄).1 := by
  have h1 := arcPoly_eq_add_crossingQuot n x₁ x₂ x₃ x₄
  have h2 := arcPoly_eq_sub_crossingQuot n x₁ x₂ x₃ x₄
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chiOneMatrices, resolutionZeroMatrices, resolutionOneMatrices, Matrix.mul_apply,
      Fin.sum_univ_two]
  · rw [h1]; ring
  · ring
  · rw [h2]; ring
  · ring

/-- `χ₁` commutes with the differentials: on the odd parts. -/
theorem chiOneMatrices_fst_mul :
    (chiOneMatrices n l x₁ x₂ x₃ x₄).1 * (resolutionOneMatrices n x₁ x₂ x₃ x₄).2
      = (resolutionZeroMatrices n x₁ x₂ x₃ x₄).2 * (chiOneMatrices n l x₁ x₂ x₃ x₄).2 := by
  have h1 := arcPoly_eq_add_crossingQuot n x₁ x₂ x₃ x₄
  have h2 := arcPoly_eq_sub_crossingQuot n x₁ x₂ x₃ x₄
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chiOneMatrices, resolutionZeroMatrices, resolutionOneMatrices, Matrix.mul_apply,
      Fin.sum_univ_two]
  · ring
  · ring
  · rw [h1, h2]; ring
  · rw [h1, h2]; ring

end matrices


end KhovanovRozansky
