import Canon.Lemmas.KhovanovRozansky.Potential
import Canon.Lemmas.MatrixFactorization.Degree

/-!
# Degrees of the polynomials of the Khovanov–Rozansky factorizations

With every variable in degree `2`, the polynomial `π` of an arc is homogeneous of degree `2 n`,
the polynomial `g` of degree `2 (n + 1)`, the polynomials `u₁`, `u₂` of a wide edge of degrees
`2 n` and `2 n - 2`, and the quotient entering `χ₀`, `χ₁` of degree `2 n - 2`.
-/

namespace KhovanovRozansky

open MatrixFactorization

variable {ι : Type}

/-- The polynomial `π`, at two polynomials homogeneous of degree `2`, is homogeneous of degree
`2 n`. -/
theorem hasDegree_arcPoly (n : ℕ) {x y : MvPolynomial ι ℚ} (hx : HasDegree x 2)
    (hy : HasDegree y 2) : HasDegree (arcPoly n x y) (2 * n) := by
  unfold arcPoly
  refine HasDegree.sum _ _ _ fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine ((hx.pow k).mul (hy.pow (n - k))).congr ?_
  push_cast [Nat.cast_sub hk']
  ring

/-- The values of the Dickson polynomials at a polynomial of degree `2`, with a parameter of
degree `4`, are homogeneous. -/
theorem hasDegree_dickson_eval {s₁ s₂ : MvPolynomial ι ℚ} (h1 : HasDegree s₁ 2)
    (h2 : HasDegree s₂ 4) (m : ℕ) :
    HasDegree ((Polynomial.dickson 1 s₂ m).eval s₁) (2 * m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 =>
      have h : (Polynomial.dickson 1 s₂ 0).eval s₁ = ((2 : ℤ) : MvPolynomial ι ℚ) := by
        simp only [Polynomial.dickson_zero]
        norm_num
      rw [h]
      exact (HasDegree.intCast 2).congr (by simp)
    | 1 =>
      rw [Polynomial.dickson_one, Polynomial.eval_X]
      exact h1.congr (by simp)
    | m + 2 =>
      rw [Polynomial.dickson_add_two]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      refine HasDegree.sub ((h1.mul (ih (m + 1) (by omega))).congr ?_)
        ((h2.mul (ih m (by omega))).congr ?_)
      · push_cast
        ring
      · push_cast
        ring

/-- The polynomial `g`, at a polynomial of degree `2` and one of degree `4`, is homogeneous of
degree `2 (n + 1)`. -/
theorem hasDegree_powerSumPoly (n : ℕ) {s₁ s₂ : MvPolynomial ι ℚ} (h1 : HasDegree s₁ 2)
    (h2 : HasDegree s₂ 4) : HasDegree (powerSumPoly n s₁ s₂) (2 * (n + 1)) := by
  have := hasDegree_dickson_eval h1 h2 (n + 1)
  exact this.congr (by push_cast; exact rfl)

/-- The value of a polynomial at the point `(1, 1, 0, 0)`. -/
noncomputable def evalTest : MvPolynomial (Fin 4) ℚ →+* ℚ :=
  MvPolynomial.eval ![1, 1, 0, 0]

/-- The polynomial `u₁` of four variables is homogeneous of degree `2 n`. -/
theorem hasDegree_wideEdgeU₁_generic (n : ℕ) :
    HasDegree (wideEdgeU₁ n (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) (MvPolynomial.X 1)
      (MvPolynomial.X 2) (MvPolynomial.X 3)) (2 * n) := by
  have hx : ∀ i : Fin 4, HasDegree (MvPolynomial.X i : MvPolynomial (Fin 4) ℚ) 2 := HasDegree.X
  have h12 : HasDegree (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 4) ℚ) 4 :=
    ((hx 0).mul (hx 1)).congr (by norm_num)
  have hv : HasDegree (MvPolynomial.X 0 + MvPolynomial.X 1
      - (MvPolynomial.X 2 + MvPolynomial.X 3) : MvPolynomial (Fin 4) ℚ) 2 :=
    ((hx 0).add (hx 1)).sub ((hx 2).add (hx 3))
  have hv0 : (MvPolynomial.X 0 + MvPolynomial.X 1
      - (MvPolynomial.X 2 + MvPolynomial.X 3) : MvPolynomial (Fin 4) ℚ) ≠ 0 := by
    intro h
    have := congrArg evalTest h
    simp [evalTest] at this
  have hh := (hasDegree_powerSumPoly n ((hx 0).add (hx 1)) h12).sub
    (hasDegree_powerSumPoly n ((hx 2).add (hx 3)) h12)
  exact (HasDegree.of_mul_eq hv hv0 hh (wideEdgeU₁_mul n _ _ _ _)).congr (by ring)

/-- The polynomial `u₂` of four variables is homogeneous of degree `2 n - 2`. -/
theorem hasDegree_wideEdgeU₂_generic (n : ℕ) :
    HasDegree (wideEdgeU₂ n (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) (MvPolynomial.X 1)
      (MvPolynomial.X 2) (MvPolynomial.X 3)) (2 * n - 2) := by
  have hx : ∀ i : Fin 4, HasDegree (MvPolynomial.X i : MvPolynomial (Fin 4) ℚ) 2 := HasDegree.X
  have h12 : HasDegree (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 4) ℚ) 4 :=
    ((hx 0).mul (hx 1)).congr (by norm_num)
  have h34 : HasDegree (MvPolynomial.X 2 * MvPolynomial.X 3 : MvPolynomial (Fin 4) ℚ) 4 :=
    ((hx 2).mul (hx 3)).congr (by norm_num)
  have hv0 : (MvPolynomial.X 0 * MvPolynomial.X 1
      - MvPolynomial.X 2 * MvPolynomial.X 3 : MvPolynomial (Fin 4) ℚ) ≠ 0 := by
    intro h
    have := congrArg evalTest h
    simp [evalTest] at this
  have hh := (hasDegree_powerSumPoly n ((hx 2).add (hx 3)) h12).sub
    (hasDegree_powerSumPoly n ((hx 2).add (hx 3)) h34)
  exact (HasDegree.of_mul_eq (h12.sub h34) hv0 hh (wideEdgeU₂_mul n _ _ _ _)).congr (by ring)

/-- The quotient entering `χ₀` and `χ₁`, of four variables, is homogeneous of degree `2 n - 2`. -/
theorem hasDegree_crossingQuot_generic (n : ℕ) :
    HasDegree (crossingQuot n (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) (MvPolynomial.X 1)
      (MvPolynomial.X 2) (MvPolynomial.X 3)) (2 * n - 2) := by
  have hx : ∀ i : Fin 4, HasDegree (MvPolynomial.X i : MvPolynomial (Fin 4) ℚ) 2 := HasDegree.X
  have hv0 : (MvPolynomial.X 0 - MvPolynomial.X 3 : MvPolynomial (Fin 4) ℚ) ≠ 0 := by
    intro h
    have := congrArg evalTest h
    simp [evalTest] at this
  have hh : HasDegree (wideEdgeU₁ n (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) (MvPolynomial.X 1)
      (MvPolynomial.X 2) (MvPolynomial.X 3) + MvPolynomial.X 0 * wideEdgeU₂ n
        (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) (MvPolynomial.X 1) (MvPolynomial.X 2)
        (MvPolynomial.X 3) - arcPoly n (MvPolynomial.X 1) (MvPolynomial.X 2)) (2 * n) :=
    ((hasDegree_wideEdgeU₁_generic n).add
      (((hx 0).mul (hasDegree_wideEdgeU₂_generic n)).congr (add_sub_cancel _ _))).sub
      (hasDegree_arcPoly n (hx 1) (hx 2))
  exact HasDegree.of_mul_eq ((hx 0).sub (hx 3)) hv0 hh (crossingQuot_mul_sub n _ _ _ _)

section atVariables

variable (n : ℕ) (i₁ i₂ i₃ i₄ : ι)

/-- The ring homomorphism that sends the four variables of the generic polynomial ring to the
variables `i₁`, `i₂`, `i₃`, `i₄`. -/
noncomputable def fourVariables : MvPolynomial (Fin 4) ℚ →+* MvPolynomial ι ℚ :=
  (MvPolynomial.rename ![i₁, i₂, i₃, i₄] : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom

/-- The polynomial `u₁` at four variables is homogeneous of degree `2 n`. -/
theorem hasDegree_wideEdgeU₁ :
    HasDegree (wideEdgeU₁ n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
      (MvPolynomial.X i₃) (MvPolynomial.X i₄)) (2 * n) := by
  have h := (hasDegree_wideEdgeU₁_generic n).rename ![i₁, i₂, i₃, i₄]
  have e := map_wideEdgeU₁ (fourVariables i₁ i₂ i₃ i₄) n (MvPolynomial.X 0) (MvPolynomial.X 1)
    (MvPolynomial.X 2) (MvPolynomial.X 3)
  simp only [fourVariables, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X] at e
  rw [e] at h
  exact h

/-- The polynomial `u₂` at four variables is homogeneous of degree `2 n - 2`. -/
theorem hasDegree_wideEdgeU₂ :
    HasDegree (wideEdgeU₂ n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
      (MvPolynomial.X i₃) (MvPolynomial.X i₄)) (2 * n - 2) := by
  have h := (hasDegree_wideEdgeU₂_generic n).rename ![i₁, i₂, i₃, i₄]
  have e := map_wideEdgeU₂ (fourVariables i₁ i₂ i₃ i₄) n (MvPolynomial.X 0) (MvPolynomial.X 1)
    (MvPolynomial.X 2) (MvPolynomial.X 3)
  simp only [fourVariables, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X] at e
  rw [e] at h
  exact h

/-- The quotient entering `χ₀` and `χ₁`, at four variables, is homogeneous of degree
`2 n - 2`. -/
theorem hasDegree_crossingQuot :
    HasDegree (crossingQuot n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
      (MvPolynomial.X i₃) (MvPolynomial.X i₄)) (2 * n - 2) := by
  have h := (hasDegree_crossingQuot_generic n).rename ![i₁, i₂, i₃, i₄]
  have e := map_crossingQuot (fourVariables i₁ i₂ i₃ i₄) n (MvPolynomial.X 0) (MvPolynomial.X 1)
    (MvPolynomial.X 2) (MvPolynomial.X 3)
  simp only [fourVariables, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X] at e
  rw [e] at h
  exact h

end atVariables

/-! ### The entries of the matrices -/

section matrices

variable (n : ℕ) (i₁ i₂ i₃ i₄ : ι)

/-- Degrees of the entries of the first matrix of the resolution `Γ⁰`. -/
theorem hasDegree_resolutionZeroMatrices_fst (i j : Fin 2) :
    HasDegree ((resolutionZeroMatrices n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
      (MvPolynomial.X i₃) (MvPolynomial.X i₄)).1 i j)
      ((![0, 2 - 2 * (n : ℤ)] : Fin 2 → ℤ) j + (n + 1) - (![1 - (n : ℤ), 1 - n] : Fin 2 → ℤ) i) := by
  have hx : ∀ i : ι, HasDegree (MvPolynomial.X i : MvPolynomial ι ℚ) 2 := HasDegree.X
  fin_cases i <;> fin_cases j
  · exact (hasDegree_arcPoly n (hx i₁) (hx i₄)).congr (by simp; ring)
  · exact ((hx i₂).sub (hx i₃)).congr (by simp; ring)
  · exact (hasDegree_arcPoly n (hx i₂) (hx i₃)).congr (by simp; ring)
  · exact ((hx i₄).sub (hx i₁)).congr (by simp; ring)

/-- Degrees of the entries of the second matrix of the resolution `Γ⁰`. -/
theorem hasDegree_resolutionZeroMatrices_snd (i j : Fin 2) :
    HasDegree ((resolutionZeroMatrices n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
      (MvPolynomial.X i₃) (MvPolynomial.X i₄)).2 i j)
      ((![1 - (n : ℤ), 1 - n] : Fin 2 → ℤ) j + (n + 1) - (![0, 2 - 2 * (n : ℤ)] : Fin 2 → ℤ) i) := by
  have hx : ∀ i : ι, HasDegree (MvPolynomial.X i : MvPolynomial ι ℚ) 2 := HasDegree.X
  fin_cases i <;> fin_cases j
  · exact ((hx i₁).sub (hx i₄)).congr (by simp; ring)
  · exact ((hx i₂).sub (hx i₃)).congr (by simp; ring)
  · exact (hasDegree_arcPoly n (hx i₂) (hx i₃)).congr (by simp; ring)
  · exact (hasDegree_arcPoly n (hx i₁) (hx i₄)).neg.congr (by simp; ring)

/-- Degrees of the entries of the first matrix of the resolution `Γ¹`. -/
theorem hasDegree_resolutionOneMatrices_fst (i j : Fin 2) :
    HasDegree ((resolutionOneMatrices n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
      (MvPolynomial.X i₃) (MvPolynomial.X i₄)).1 i j)
      ((![0, 4 - 2 * (n : ℤ)] : Fin 2 → ℤ) j + (n + 1) - (![1 - (n : ℤ), 3 - n] : Fin 2 → ℤ) i) := by
  have hx : ∀ i : ι, HasDegree (MvPolynomial.X i : MvPolynomial ι ℚ) 2 := HasDegree.X
  fin_cases i <;> fin_cases j
  · exact (hasDegree_wideEdgeU₁ n i₁ i₂ i₃ i₄).congr (by simp; ring)
  · exact (((hx i₁).mul (hx i₂)).sub ((hx i₃).mul (hx i₄))).congr (by simp; ring)
  · exact (hasDegree_wideEdgeU₂ n i₁ i₂ i₃ i₄).congr (by simp; ring)
  · exact ((((hx i₃).add (hx i₄)).sub (hx i₁)).sub (hx i₂)).congr (by simp; ring)

/-- Degrees of the entries of the second matrix of the resolution `Γ¹`. -/
theorem hasDegree_resolutionOneMatrices_snd (i j : Fin 2) :
    HasDegree ((resolutionOneMatrices n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
      (MvPolynomial.X i₃) (MvPolynomial.X i₄)).2 i j)
      ((![1 - (n : ℤ), 3 - n] : Fin 2 → ℤ) j + (n + 1) - (![0, 4 - 2 * (n : ℤ)] : Fin 2 → ℤ) i) := by
  have hx : ∀ i : ι, HasDegree (MvPolynomial.X i : MvPolynomial ι ℚ) 2 := HasDegree.X
  fin_cases i <;> fin_cases j
  · exact ((((hx i₁).add (hx i₂)).sub (hx i₃)).sub (hx i₄)).congr (by simp; ring)
  · exact (((hx i₁).mul (hx i₂)).sub ((hx i₃).mul (hx i₄))).congr (by simp; ring)
  · exact (hasDegree_wideEdgeU₂ n i₁ i₂ i₃ i₄).congr (by simp; ring)
  · exact (hasDegree_wideEdgeU₁ n i₁ i₂ i₃ i₄).neg.congr (by simp; ring)

variable (μ l : ℤ)

/-- Degrees of the entries of the matrix of `χ₀` on the even parts. -/
theorem hasDegree_chiZeroMatrices_fst (i j : Fin 2) :
    HasDegree ((chiZeroMatrices n μ (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
      (MvPolynomial.X i₃) (MvPolynomial.X i₄)).1 i j)
      ((![1 - (n : ℤ), 3 - 3 * n] : Fin 2 → ℤ) j - (![-1 - (n : ℤ), 3 - 3 * n] : Fin 2 → ℤ) i) := by
  have hx : ∀ i : ι, HasDegree (MvPolynomial.X i : MvPolynomial ι ℚ) 2 := HasDegree.X
  have hz : ∀ z : ℤ, HasDegree (z : MvPolynomial ι ℚ) 0 := HasDegree.intCast
  fin_cases i <;> fin_cases j
  · exact (((hx i₄).sub (hx i₂)).add (((hz μ).mul ((((hx i₁).add (hx i₂)).sub (hx i₃)).sub
      (hx i₄))).congr (zero_add 2))).congr (by simp)
  · exact HasDegree.zero _
  · exact (((((hz μ).sub ((hz 1).congr rfl)).mul (hasDegree_wideEdgeU₂ n i₁ i₂ i₃ i₄)).congr
      (zero_add _)).add (hasDegree_crossingQuot n i₁ i₂ i₃ i₄)).congr (by simp; ring)
  · exact HasDegree.one.congr (by simp)

/-- Degrees of the entries of the matrix of `χ₀` on the odd parts. -/
theorem hasDegree_chiZeroMatrices_snd (i j : Fin 2) :
    HasDegree ((chiZeroMatrices n μ (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
      (MvPolynomial.X i₃) (MvPolynomial.X i₄)).2 i j)
      ((![2 - 2 * (n : ℤ), 2 - 2 * n] : Fin 2 → ℤ) j - (![-2 * (n : ℤ), 2 - 2 * n] : Fin 2 → ℤ) i) := by
  have hx : ∀ i : ι, HasDegree (MvPolynomial.X i : MvPolynomial ι ℚ) 2 := HasDegree.X
  have hz : ∀ z : ℤ, HasDegree (z : MvPolynomial ι ℚ) 0 := HasDegree.intCast
  fin_cases i <;> fin_cases j
  · exact ((hx i₄).add (((hz μ).mul ((hx i₁).sub (hx i₄))).congr (zero_add 2))).congr
      (by simp)
  · exact ((((hz μ).mul ((hx i₂).sub (hx i₃))).congr (zero_add 2)).sub (hx i₂)).congr
      (by simp)
  · exact HasDegree.one.neg.congr (by simp)
  · exact HasDegree.one.congr (by simp)

/-- Degrees of the entries of the matrix of `χ₁` on the even parts. -/
theorem hasDegree_chiOneMatrices_fst (i j : Fin 2) :
    HasDegree ((chiOneMatrices n l (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
      (MvPolynomial.X i₃) (MvPolynomial.X i₄)).1 i j)
      ((![(n : ℤ) - 1, 3 - n] : Fin 2 → ℤ) j - (![(n : ℤ) - 1, 1 - n] : Fin 2 → ℤ) i) := by
  have hx : ∀ i : ι, HasDegree (MvPolynomial.X i : MvPolynomial ι ℚ) 2 := HasDegree.X
  have hz : ∀ z : ℤ, HasDegree (z : MvPolynomial ι ℚ) 0 := HasDegree.intCast
  fin_cases i <;> fin_cases j
  · exact HasDegree.one.congr (by simp)
  · exact HasDegree.zero _
  · exact ((((hz l).mul (hasDegree_wideEdgeU₂ n i₁ i₂ i₃ i₄)).congr (zero_add _)).sub
      (hasDegree_crossingQuot n i₁ i₂ i₃ i₄)).congr (by simp; ring)
  · exact (((((hz l).mul ((((hx i₃).add (hx i₄)).sub (hx i₁)).sub (hx i₂))).congr
      (zero_add 2)).add (hx i₁)).sub (hx i₃)).congr (by simp)

/-- Degrees of the entries of the matrix of `χ₁` on the odd parts. -/
theorem hasDegree_chiOneMatrices_snd (i j : Fin 2) :
    HasDegree ((chiOneMatrices n l (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
      (MvPolynomial.X i₃) (MvPolynomial.X i₄)).2 i j)
      ((![0, 2] : Fin 2 → ℤ) j - (![0, 0] : Fin 2 → ℤ) i) := by
  have hx : ∀ i : ι, HasDegree (MvPolynomial.X i : MvPolynomial ι ℚ) 2 := HasDegree.X
  have hz : ∀ z : ℤ, HasDegree (z : MvPolynomial ι ℚ) 0 := HasDegree.intCast
  fin_cases i <;> fin_cases j
  · exact HasDegree.one.congr (by simp)
  · exact ((hx i₃).add (((hz l).mul ((hx i₂).sub (hx i₃))).congr (zero_add 2))).congr
      (by simp)
  · exact HasDegree.one.congr (by simp)
  · exact ((hx i₁).add (((hz l).mul ((hx i₄).sub (hx i₁))).congr (zero_add 2))).congr
      (by simp)

end matrices

end KhovanovRozansky
