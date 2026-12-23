import Canon.Lemmas.KhovanovRozansky.Moves.BigonPoly
import Canon.Lemmas.KhovanovRozansky.Moves.BigonModel
import Canon.Lemmas.MatrixFactorization.CompanionQuotMat

/-!
# The finite model of the second Reidemeister move and its companion representations

For two strands of opposite directions that cross twice and the exponent `n = k + 1`, the
polynomials of the wiring in the five variables `x₀, …, x₃` and `y = x₄` act on the two quotients
of `ℚ[x₀, …, x₃][y]` by the monic forms `G'` of `f0` and `G'' = (y - (x₀ - x₂)) G'` of `F0`
through the companion representations.  This file names the data `KhovanovRozansky.Bigon.data`
of the finite model (`KhovanovRozansky.BigonData`) and computes the matrices of the entries
`-f2`, `-A y`, `-f2 y`, `-A` and `y` of the second row of the wiring: they are the matrices of the
vertices `BigonData.L`, `BigonData.N` and of the maps `BigonData.q`, `BigonData.pL` of the model.

## Main results

* `KhovanovRozansky.Bigon.data`: the data of the model.
* `KhovanovRozansky.Bigon.rename_data_w`: its potential is `A sg`.
* `KhovanovRozansky.Bigon.companionAlgHom_f0Coeff_neg_f2`,
  `KhovanovRozansky.Bigon.companionAlgHom_F0Coeff_neg_f2`: the matrix of `-f2` on the two
  quotients is that of the multiplication by `θ (G - G(0)) / y`.
-/

open MatrixFactorization MvPolynomial

namespace MatrixFactorization

/-- The quotient by the variable of the product of `t - a` and a polynomial `G`. -/
theorem divX_X_sub_C_mul {R : Type*} [CommRing R] (a : R) (G : Polynomial R) :
    ((Polynomial.X - Polynomial.C a) * G).divX = G - Polynomial.C a * G.divX := by
  ext j
  rw [Polynomial.coeff_divX, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_divX]

end MatrixFactorization

namespace KhovanovRozansky

namespace Bigon

/-- The data of the finite model of the bigon for `n = k + 1`: `G' = f0Monic k`,
`δ = x₀ - x₂`, `A = x₃ - x₀`, `l = k + 2`, `c = 1 - n`. -/
noncomputable def data (k : ℕ) : BigonData (Fin 4) (k + 1) where
  d := k
  n_eq := rfl
  G := f0Monic k
  monic := monic_f0Monic k
  natDegree_eq := natDegree_f0Monic k
  isHomPoly := isHomPoly_f0Monic k
  δ := X 0 - X 2
  A := X 3 - X 0
  hasDegree_δ := (HasDegree.X 0).sub (HasDegree.X 2)
  hasDegree_A := (HasDegree.X 3).sub (HasDegree.X 0)
  l := (k : ℚ) + 2
  l_ne := natCast_add_two_ne_zero k
  c := 1 - ((k + 1 : ℕ) : ℤ)

variable (k : ℕ)

/-- The polynomial `σ` of the model is `sg` of the four ends. -/
theorem data_σ : (data k).σ = BigonPoly.sg (k + 1) (X 0) (X 2) (X 3) := by
  rw [sg_eq_mul_coeff_zero]
  show C ((k : ℚ) + 2) * (X 0 - X 2) * (f0Monic k).coeff 0 = _
  ring

/-- The polynomial `σ` of the model in the five variables. -/
theorem rename_data_σ : rename Fin.castSucc (data k).σ = sg (k + 1) := by
  rw [data_σ, rename_sg]

/-- The polynomial `A` of the model in the five variables. -/
theorem rename_data_A : rename Fin.castSucc (data k).A = A := by
  show rename Fin.castSucc (X 3 - X 0 : MvPolynomial (Fin 4) ℚ) = X 3 - X 0
  rw [map_sub, rename_X, rename_X]
  rfl

/-- The polynomial `δ` of the model in the five variables. -/
theorem rename_data_δ : rename Fin.castSucc (data k).δ = d := by
  show rename Fin.castSucc (X 0 - X 2 : MvPolynomial (Fin 4) ℚ) = X 0 - X 2
  rw [map_sub, rename_X, rename_X]
  rfl

/-- The potential of the model in the five variables. -/
theorem rename_data_w : rename Fin.castSucc (data k).w = A * sg (k + 1) := by
  rw [BigonData.w, map_mul, rename_data_A, rename_data_σ]

/-! ### The companion representations on the entries of the wiring -/

/-- `F0` acts by zero on the quotient by the monic form of `f0`. -/
theorem companionAlgHom_f0Coeff_F0 :
    companionAlgHom Fin.castSucc (f0Coeff k) (F0 (k + 1)) = 0 := by
  rw [F0_eq_monicOutside, monicOutside_F0Coeff, map_mul, map_mul,
    companionAlgHom_monicOutside _ (Fin.castSucc_injective 4)
      ((notMem_range_castSucc_iff 4).2 rfl), mul_zero, mul_zero]

/-- `F0` acts by zero on the quotient by its monic form. -/
theorem companionAlgHom_F0Coeff_F0 :
    companionAlgHom Fin.castSucc (F0Coeff k) (F0 (k + 1)) = 0 := by
  rw [F0_eq_monicOutside, map_mul,
    companionAlgHom_monicOutside _ (Fin.castSucc_injective 4)
      ((notMem_range_castSucc_iff 4).2 rfl), mul_zero]

variable {k} in
/-- `-f2 y = -(F0 + σ)` acts by the scalar `-σ` on a quotient on which `F0` acts by zero. -/
theorem companionAlgHom_neg_f2_mul_X {r : ℕ} {c : Fin r → MvPolynomial (Fin 4) ℚ}
    (h : companionAlgHom Fin.castSucc c (F0 (k + 1)) = 0) :
    companionAlgHom Fin.castSucc c (-f2 (k + 1) * X 4)
      = -((data k).σ • (1 : Matrix (Fin r) (Fin r) (MvPolynomial (Fin 4) ℚ))) := by
  have e : -f2 (k + 1) * X 4 = -(F0 (k + 1) + rename Fin.castSucc (data k).σ) := by
    rw [rename_data_σ, ← F2_sub_F0, ← mul_f2]
    ring
  rw [e, map_neg, map_add, h, zero_add, companionAlgHom_rename _ (Fin.castSucc_injective 4)]

/-- `-A` acts by the scalar `-A` on every quotient. -/
theorem companionAlgHom_neg_A {r : ℕ} (c : Fin r → MvPolynomial (Fin 4) ℚ) :
    companionAlgHom Fin.castSucc c (-A)
      = -((data k).A • (1 : Matrix (Fin r) (Fin r) (MvPolynomial (Fin 4) ℚ))) := by
  rw [← rename_data_A k, map_neg, companionAlgHom_rename _ (Fin.castSucc_injective 4)]

/-- The value at `y = x₄` of a polynomial in one variable over the ring of the four ends acts by
the matrix of the multiplication by that polynomial. -/
theorem companionAlgHom_eval₂_X_four {r : ℕ} (c : Fin r → MvPolynomial (Fin 4) ℚ)
    (q : Polynomial (MvPolynomial (Fin 4) ℚ)) :
    companionAlgHom Fin.castSucc c (q.eval₂
        (rename Fin.castSucc : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 5) ℚ).toRingHom
        (X 4))
      = quotMat (companionPolynomial c) r r q :=
  companionAlgHom_eval₂ (Fin.castSucc_injective 4) ((notMem_range_castSucc_iff 4).2 rfl) c q

/-- `y (-A)` is the value at `y = x₄` of `-(A t)`. -/
theorem X_mul_neg_A_eq_eval₂ :
    (X 4 * -A : MvPolynomial (Fin 5) ℚ)
      = (-(Polynomial.C (data k).A * Polynomial.X)).eval₂
        (rename Fin.castSucc : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 5) ℚ).toRingHom
        (X 4) := by
  rw [Polynomial.eval₂_neg, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
  have h : (rename Fin.castSucc : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 5) ℚ).toRingHom
      (data k).A = A := rename_data_A k
  rw [h]
  ring

/-- `y` is the value at `y = x₄` of `1 t`. -/
theorem X_eq_eval₂ :
    (X 4 : MvPolynomial (Fin 5) ℚ)
      = (Polynomial.C (C 1) * Polynomial.X : Polynomial (MvPolynomial (Fin 4) ℚ)).eval₂
        (rename Fin.castSucc : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 5) ℚ).toRingHom
        (X 4) := by
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, C_1, map_one, one_mul]

/-- `-f2` is the value at `y = x₄` of `-(k + 2)` times the monic form of `F0` with its constant
term removed and divided by `t`. -/
theorem neg_f2_eq_eval₂ :
    -f2 (k + 1)
      = (Polynomial.C (-C ((k : ℚ) + 2)) * (F0Monic k).divX).eval₂
        (rename Fin.castSucc : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 5) ℚ).toRingHom
        (X 4) := by
  rw [f2_eq, companionPolynomial_F0Coeff, Polynomial.eval₂_mul, Polynomial.eval₂_C, map_neg]
  have h : (rename Fin.castSucc : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 5) ℚ).toRingHom
      (C ((k : ℚ) + 2)) = C ((k : ℚ) + 2) := rename_C _ _
  rw [h, neg_mul]

/-- The polynomial `y - d` as a value of a polynomial in one variable. -/
theorem X_sub_d_eq_eval₂ :
    (X 4 - d : MvPolynomial (Fin 5) ℚ)
      = (Polynomial.C (C 1) * (Polynomial.X - Polynomial.C (data k).δ)).eval₂
        (rename Fin.castSucc : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 5) ℚ).toRingHom
        (X 4) := by
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_sub, Polynomial.eval₂_X,
    Polynomial.eval₂_C, C_1, map_one, one_mul]
  have h : (rename Fin.castSucc : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 5) ℚ).toRingHom
      (data k).δ = d := rename_data_δ k
  rw [h]

/-! ### The entries of the row `Q` on the quotient by `G'` (rank `k`) -/

theorem companionAlgHom_f0Coeff_neg_f2_mul_X :
    companionAlgHom Fin.castSucc (f0Coeff k) (-f2 (k + 1) * X 4)
      = -((data k).σ • (1 : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 4) ℚ))) :=
  companionAlgHom_neg_f2_mul_X (companionAlgHom_f0Coeff_F0 k)

theorem companionAlgHom_f0Coeff_neg_A :
    companionAlgHom Fin.castSucc (f0Coeff k) (-A)
      = -((data k).A • (1 : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 4) ℚ))) :=
  companionAlgHom_neg_A k _

/-- On the quotient by `G'`, the matrix of `-f2` is that of `l δ (G' - G'(0)) / y`: modulo `G'`,
`-l (G'' - G''(0)) / y = l δ (G' - G'(0)) / y`, since `G'' = (y - δ) G'`. -/
theorem companionAlgHom_f0Coeff_neg_f2 :
    companionAlgHom Fin.castSucc (f0Coeff k) (-f2 (k + 1))
      = quotMat ((data k).poly false) k k
        (Polynomial.C ((data k).θ false) * ((data k).poly false).divX) := by
  rw [neg_f2_eq_eval₂, companionAlgHom_eval₂_X_four, companionPolynomial_f0Coeff]
  refine quotMat_eq_of_dvd_sub (monic_f0Monic k) k k ⟨-Polynomial.C (C ((k : ℚ) + 2)), ?_⟩
  show Polynomial.C (-C ((k : ℚ) + 2)) * (F0Monic k).divX
      - Polynomial.C (C ((k : ℚ) + 2) * (X 0 - X 2)) * (f0Monic k).divX
    = f0Monic k * -Polynomial.C (C ((k : ℚ) + 2))
  rw [F0Monic, divX_X_sub_C_mul, Polynomial.C_neg, Polynomial.C_mul]
  ring

theorem companionAlgHom_f0Coeff_X_mul_neg_A :
    companionAlgHom Fin.castSucc (f0Coeff k) (X 4 * -A)
      = quotMat ((data k).poly false) k k (-(Polynomial.C (data k).A * Polynomial.X)) := by
  rw [X_mul_neg_A_eq_eval₂ k, companionAlgHom_eval₂_X_four, companionPolynomial_f0Coeff]
  rfl

theorem companionAlgHom_f0Coeff_X :
    companionAlgHom Fin.castSucc (f0Coeff k) (X 4)
      = quotMat ((data k).poly false) k k (Polynomial.C (C 1) * Polynomial.X) := by
  rw [X_eq_eval₂, companionAlgHom_eval₂_X_four, companionPolynomial_f0Coeff]
  rfl

/-! ### The entries of the row `Q` on the quotient by `G''` (rank `k + 1`) -/

theorem companionAlgHom_F0Coeff_neg_f2_mul_X :
    companionAlgHom Fin.castSucc (F0Coeff k) (-f2 (k + 1) * X 4)
      = -((data k).σ • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial (Fin 4) ℚ))) :=
  companionAlgHom_neg_f2_mul_X (companionAlgHom_F0Coeff_F0 k)

theorem companionAlgHom_F0Coeff_neg_A :
    companionAlgHom Fin.castSucc (F0Coeff k) (-A)
      = -((data k).A • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial (Fin 4) ℚ))) :=
  companionAlgHom_neg_A k _

/-- On the quotient by `G''`, the matrix of `-f2` is that of `-l (G'' - G''(0)) / y`. -/
theorem companionAlgHom_F0Coeff_neg_f2 :
    companionAlgHom Fin.castSucc (F0Coeff k) (-f2 (k + 1))
      = quotMat ((data k).poly true) (k + 1) (k + 1)
        (Polynomial.C ((data k).θ true) * ((data k).poly true).divX) := by
  rw [neg_f2_eq_eval₂, companionAlgHom_eval₂_X_four, companionPolynomial_F0Coeff]
  rfl

theorem companionAlgHom_F0Coeff_X_mul_neg_A :
    companionAlgHom Fin.castSucc (F0Coeff k) (X 4 * -A)
      = quotMat ((data k).poly true) (k + 1) (k + 1)
        (-(Polynomial.C (data k).A * Polynomial.X)) := by
  rw [X_mul_neg_A_eq_eval₂ k, companionAlgHom_eval₂_X_four, companionPolynomial_F0Coeff]
  rfl

theorem companionAlgHom_F0Coeff_X :
    companionAlgHom Fin.castSucc (F0Coeff k) (X 4)
      = quotMat ((data k).poly true) (k + 1) (k + 1) (Polynomial.C (C 1) * Polynomial.X) := by
  rw [X_eq_eval₂, companionAlgHom_eval₂_X_four, companionPolynomial_F0Coeff]
  rfl

end Bigon

end KhovanovRozansky
