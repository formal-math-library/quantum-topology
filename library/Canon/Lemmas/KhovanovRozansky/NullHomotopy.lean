/-
Null-homotopic multiplications on the factorizations of arcs and of resolved crossings.
-/
import Canon.Lemmas.MatrixFactorization.NullHomotopy
import Canon.KhovanovRozansky.Resolution
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Powers of the variables act by null-homotopic maps

On the factorization of an arc, and on the factorizations of the two resolutions of a crossing,
the multiplication by the `n`-th power of the variable at each of the marks involved is
homotopic to zero.
-/

open MatrixFactorization

namespace KhovanovRozansky

/-! ### The polynomial `π` modulo `x - y` -/

section arcPoly

variable {A : Type*} [CommRing A]

/-- Modulo `x - y`, the polynomial `π(x, y)` is `(n + 1) xⁿ`. -/
theorem sub_dvd_succ_mul_pow_left_sub_arcPoly (n : ℕ) (x y : A) :
    x - y ∣ ((n + 1 : ℕ) : A) * x ^ n - arcPoly n x y := by
  have h : ((n + 1 : ℕ) : A) * x ^ n - arcPoly n x y
      = ∑ k ∈ Finset.range (n + 1), x ^ k * (x ^ (n - k) - y ^ (n - k)) := by
    have h1 : ((n + 1 : ℕ) : A) * x ^ n = ∑ _k ∈ Finset.range (n + 1), x ^ n := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h1, arcPoly, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hk']
  rw [h]
  exact Finset.dvd_sum fun k _ => (sub_dvd_pow_sub_pow x y (n - k)).mul_left _

/-- Modulo `x - y`, the polynomial `π(x, y)` is `(n + 1) yⁿ`. -/
theorem sub_dvd_succ_mul_pow_right_sub_arcPoly (n : ℕ) (x y : A) :
    x - y ∣ ((n + 1 : ℕ) : A) * y ^ n - arcPoly n x y := by
  have h : ((n + 1 : ℕ) : A) * y ^ n - arcPoly n x y
      = ∑ k ∈ Finset.range (n + 1), (y ^ k - x ^ k) * y ^ (n - k) := by
    have h1 : ((n + 1 : ℕ) : A) * y ^ n = ∑ _k ∈ Finset.range (n + 1), y ^ n := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h1, arcPoly, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [sub_mul, ← pow_add, Nat.add_sub_cancel' hk']
  rw [h]
  exact Finset.dvd_sum fun k _ => (dvd_sub_comm.mp (sub_dvd_pow_sub_pow x y k)).mul_right _

end arcPoly

end KhovanovRozansky

namespace MatrixFactorization

variable {ι : Type}

/-! ### Homotopies given by matrices -/

/-- For two square matrices `D`, `H` with `D H + H D = r`, the linear maps of `D` and `H`
satisfy the same equation. -/
theorem toLin'_comp_add_comp {G : Type} [Fintype G] [DecidableEq G]
    {D H : Matrix G G (MvPolynomial ι ℚ)} {r : MvPolynomial ι ℚ}
    (e : D * H + H * D = r • (1 : Matrix G G (MvPolynomial ι ℚ))) (x : G → MvPolynomial ι ℚ) :
    Matrix.toLin' D (Matrix.toLin' H x) + Matrix.toLin' H (Matrix.toLin' D x) = r • x := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.add_apply,
    ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_add, e, Matrix.toLin'_apply,
    Matrix.smul_mulVec, Matrix.one_mulVec]

/-- On the Koszul factorization `{a, b}` the multiplication by `a` is homotopic to zero. -/
theorem isNullHomotopic_koszul_left (n : ℕ) (a b : MvPolynomial ι ℚ) (k : ℤ) (ha : HasDegree a k)
    (hb : HasDegree b (2 * (n + 1) - k)) : (koszul n a b k ha hb).IsNullHomotopic a := by
  have e : !![0, b; a, 0] * !![0, 1; 0, 0] + !![0, 1; 0, 0] * !![0, b; a, 0]
      = a • (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  exact ⟨Matrix.toLin' !![0, 1; 0, 0], fun x => toLin'_comp_add_comp e x⟩

/-- On the Koszul factorization `{a, b}` the multiplication by `b` is homotopic to zero. -/
theorem isNullHomotopic_koszul_right (n : ℕ) (a b : MvPolynomial ι ℚ) (k : ℤ)
    (ha : HasDegree a k) (hb : HasDegree b (2 * (n + 1) - k)) :
    (koszul n a b k ha hb).IsNullHomotopic b := by
  have e : !![0, b; a, 0] * !![0, 0; 1, 0] + !![0, 0; 1, 0] * !![0, b; a, 0]
      = b • (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  exact ⟨Matrix.toLin' !![0, 0; 1, 0], fun x => toLin'_comp_add_comp e x⟩

namespace GradedFactorization

variable {n : ℕ} {w : MvPolynomial ι ℚ}

/-- On a factorization given by two matrices `D₀`, `D₁`, the multiplication by `r` is homotopic
to zero as soon as two matrices `H₀`, `H₁` satisfy `D₁ H₀ + H₁ D₀ = r` and
`D₀ H₁ + H₀ D₁ = r`. -/
theorem isNullHomotopic_ofMatrix {G₀ G₁ : Type} [Fintype G₀] [DecidableEq G₀] [Fintype G₁]
    [DecidableEq G₁] {deg₀ : G₀ → ℤ} {deg₁ : G₁ → ℤ} {D₀ : Matrix G₁ G₀ (MvPolynomial ι ℚ)}
    {D₁ : Matrix G₀ G₁ (MvPolynomial ι ℚ)}
    (h₀ : ∀ i j, HasDegree (D₀ i j) (deg₀ j + (n + 1) - deg₁ i))
    (h₁ : ∀ i j, HasDegree (D₁ i j) (deg₁ j + (n + 1) - deg₀ i))
    (h₁₀ : D₁ * D₀ = w • (1 : Matrix G₀ G₀ (MvPolynomial ι ℚ)))
    (h₀₁ : D₀ * D₁ = w • (1 : Matrix G₁ G₁ (MvPolynomial ι ℚ))) {r : MvPolynomial ι ℚ}
    (H₀ : Matrix G₁ G₀ (MvPolynomial ι ℚ)) (H₁ : Matrix G₀ G₁ (MvPolynomial ι ℚ))
    (e₀ : D₁ * H₀ + H₁ * D₀ = r • (1 : Matrix G₀ G₀ (MvPolynomial ι ℚ)))
    (e₁ : D₀ * H₁ + H₀ * D₁ = r • (1 : Matrix G₁ G₁ (MvPolynomial ι ℚ))) :
    (ofMatrix (n := n) (w := w) deg₀ deg₁ D₀ D₁ h₀ h₁ h₁₀ h₀₁).IsNullHomotopic r := by
  have e : Matrix.fromBlocks 0 D₁ D₀ 0 * Matrix.fromBlocks 0 H₁ H₀ 0
      + Matrix.fromBlocks 0 H₁ H₀ 0 * Matrix.fromBlocks 0 D₁ D₀ 0
        = r • (1 : Matrix (G₀ ⊕ G₁) (G₀ ⊕ G₁) (MvPolynomial ι ℚ)) := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, e₀, e₁]
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero, smul_zero]
  exact ⟨Matrix.toLin' (Matrix.fromBlocks 0 H₁ H₀ 0), fun x => toLin'_comp_add_comp e x⟩

/-- On the factorization of rank two given by the matrices `!![a₁, b₂; a₂, -b₁]` and
`!![b₁, b₂; a₂, -a₁]`, the matrix form of the tensor product of the Koszul factorizations
`{a₁, b₁}` and `{a₂, b₂}`, the multiplication by every element of the ideal generated by `a₁`,
`b₁`, `a₂`, `b₂` is homotopic to zero. -/
theorem span_le_nullHomotopicIdeal_ofMatrix {deg₀ deg₁ : Fin 2 → ℤ}
    {a₁ b₁ a₂ b₂ a₁' b₁' : MvPolynomial ι ℚ}
    (h₀ : ∀ i j, HasDegree (!![a₁, b₂; a₂, b₁'] i j) (deg₀ j + (n + 1) - deg₁ i))
    (h₁ : ∀ i j, HasDegree (!![b₁, b₂; a₂, a₁'] i j) (deg₁ j + (n + 1) - deg₀ i))
    (h₁₀ : !![b₁, b₂; a₂, a₁'] * !![a₁, b₂; a₂, b₁']
      = w • (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)))
    (h₀₁ : !![a₁, b₂; a₂, b₁'] * !![b₁, b₂; a₂, a₁']
      = w • (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)))
    (ha : a₁' = -a₁) (hb : b₁' = -b₁) :
    Ideal.span {a₁, b₁, a₂, b₂} ≤ (ofMatrix (n := n) (w := w) deg₀ deg₁ !![a₁, b₂; a₂, b₁']
      !![b₁, b₂; a₂, a₁'] h₀ h₁ h₁₀ h₀₁).nullHomotopicIdeal := by
  subst ha hb
  rw [Ideal.span_le]
  intro r hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact isNullHomotopic_ofMatrix h₀ h₁ h₁₀ h₀₁ !![0, 0; 0, -1] !![1, 0; 0, 0]
      (by ext i j; fin_cases i <;> fin_cases j <;> simp)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  · exact isNullHomotopic_ofMatrix h₀ h₁ h₁₀ h₀₁ !![1, 0; 0, 0] !![0, 0; 0, -1]
      (by ext i j; fin_cases i <;> fin_cases j <;> simp)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  · exact isNullHomotopic_ofMatrix h₀ h₁ h₁₀ h₀₁ !![0, 1; 0, 0] !![0, 1; 0, 0]
      (by ext i j; fin_cases i <;> fin_cases j <;> simp)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  · exact isNullHomotopic_ofMatrix h₀ h₁ h₁₀ h₀₁ !![0, 0; 1, 0] !![0, 0; 1, 0]
      (by ext i j; fin_cases i <;> fin_cases j <;> simp)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp)

/-! ### From `π` and `x - y` to the powers of `x` and `y` -/

/-- A multiplication is null-homotopic as soon as a positive integer multiple of it is. -/
theorem IsNullHomotopic.of_natCast_succ_mul {M : GradedFactorization ι n w}
    {r : MvPolynomial ι ℚ} (k : ℕ)
    (h : M.IsNullHomotopic (((k + 1 : ℕ) : MvPolynomial ι ℚ) * r)) : M.IsNullHomotopic r := by
  have e : (MvPolynomial.C (1 / ((k : ℚ) + 1)) : MvPolynomial ι ℚ)
      * (((k + 1 : ℕ) : MvPolynomial ι ℚ) * r) = r := by
    rw [← mul_assoc, ← map_natCast (MvPolynomial.C (σ := ι) (R := ℚ)) (k + 1), ← map_mul]
    have e1 : (1 / ((k : ℚ) + 1)) * ((k + 1 : ℕ) : ℚ) = 1 := by
      rw [Nat.cast_add_one]
      exact one_div_mul_cancel (Nat.cast_add_one_ne_zero k)
    rw [e1, map_one, one_mul]
  exact e ▸ h.mul_left _

/-- If the multiplications by `π(x, y)` and by `x - y` are null-homotopic, then so is the
multiplication by `xᵏ`, for `π` of degree `k`. -/
theorem IsNullHomotopic.pow_left_of_arcPoly {M : GradedFactorization ι n w} {k : ℕ}
    {x y : MvPolynomial ι ℚ} (ha : M.IsNullHomotopic (KhovanovRozansky.arcPoly k x y))
    (hb : M.IsNullHomotopic (x - y)) : M.IsNullHomotopic (x ^ k) := by
  obtain ⟨q, hq⟩ := KhovanovRozansky.sub_dvd_succ_mul_pow_left_sub_arcPoly k x y
  refine IsNullHomotopic.of_natCast_succ_mul k ?_
  have e : ((k + 1 : ℕ) : MvPolynomial ι ℚ) * x ^ k
      = KhovanovRozansky.arcPoly k x y + q * (x - y) := by
    linear_combination hq
  rw [e]
  exact ha.add (hb.mul_left q)

/-- If the multiplications by `π(x, y)` and by `x - y` are null-homotopic, then so is the
multiplication by `yᵏ`, for `π` of degree `k`. -/
theorem IsNullHomotopic.pow_right_of_arcPoly {M : GradedFactorization ι n w} {k : ℕ}
    {x y : MvPolynomial ι ℚ} (ha : M.IsNullHomotopic (KhovanovRozansky.arcPoly k x y))
    (hb : M.IsNullHomotopic (x - y)) : M.IsNullHomotopic (y ^ k) := by
  obtain ⟨q, hq⟩ := KhovanovRozansky.sub_dvd_succ_mul_pow_right_sub_arcPoly k x y
  refine IsNullHomotopic.of_natCast_succ_mul k ?_
  have e : ((k + 1 : ℕ) : MvPolynomial ι ℚ) * y ^ k
      = KhovanovRozansky.arcPoly k x y + q * (x - y) := by
    linear_combination hq
  rw [e]
  exact ha.add (hb.mul_left q)

end GradedFactorization

end MatrixFactorization

namespace KhovanovRozansky

variable {ι : Type}

/-! ### Arcs and the oriented resolution -/

/-- On the factorization of an arc from the mark `j` to the mark `i`, the multiplication by
`xᵢⁿ` is homotopic to zero. -/
theorem isNullHomotopic_arcFactorization_left (n : ℕ) (i j : ι) :
    (arcFactorizationB n i j).IsNullHomotopic (MvPolynomial.X i ^ n) :=
  GradedFactorization.IsNullHomotopic.pow_left_of_arcPoly
    ((isNullHomotopic_koszul_left n _ _ _ _ _).ofEq _)
    ((isNullHomotopic_koszul_right n _ _ _ _ _).ofEq _)

/-- On the factorization of an arc from the mark `j` to the mark `i`, the multiplication by
`xⱼⁿ` is homotopic to zero. -/
theorem isNullHomotopic_arcFactorization_right (n : ℕ) (i j : ι) :
    (arcFactorizationB n i j).IsNullHomotopic (MvPolynomial.X j ^ n) :=
  GradedFactorization.IsNullHomotopic.pow_right_of_arcPoly
    ((isNullHomotopic_koszul_left n _ _ _ _ _).ofEq _)
    ((isNullHomotopic_koszul_right n _ _ _ _ _).ofEq _)

/-- On the factorization of the oriented resolution of a crossing, the multiplication by the
`n`-th power of the variable at each of the four marks is homotopic to zero. -/
theorem isNullHomotopic_resolutionZero (n : ℕ) (i₁ i₂ i₃ i₄ k : ι)
    (hk : k = i₁ ∨ k = i₂ ∨ k = i₃ ∨ k = i₄) :
    (resolutionZero n i₁ i₂ i₃ i₄).IsNullHomotopic (MvPolynomial.X k ^ n) := by
  have hI : Ideal.span {arcPoly n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₄),
      MvPolynomial.X i₁ - MvPolynomial.X i₄, arcPoly n (MvPolynomial.X i₂) (MvPolynomial.X i₃),
      MvPolynomial.X i₂ - MvPolynomial.X i₃}
        ≤ (resolutionZero n i₁ i₂ i₃ i₄).nullHomotopicIdeal :=
    GradedFactorization.span_le_nullHomotopicIdeal_ofMatrix _ _ _ _ rfl (neg_sub _ _).symm
  have h₁ : (resolutionZero n i₁ i₂ i₃ i₄).IsNullHomotopic
      (arcPoly n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₄)) :=
    hI (Ideal.subset_span (by simp))
  have h₂ : (resolutionZero n i₁ i₂ i₃ i₄).IsNullHomotopic
      ((MvPolynomial.X i₁ : MvPolynomial ι ℚ) - MvPolynomial.X i₄) :=
    hI (Ideal.subset_span (by simp))
  have h₃ : (resolutionZero n i₁ i₂ i₃ i₄).IsNullHomotopic
      (arcPoly n (MvPolynomial.X i₂ : MvPolynomial ι ℚ) (MvPolynomial.X i₃)) :=
    hI (Ideal.subset_span (by simp))
  have h₄ : (resolutionZero n i₁ i₂ i₃ i₄).IsNullHomotopic
      ((MvPolynomial.X i₂ : MvPolynomial ι ℚ) - MvPolynomial.X i₃) :=
    hI (Ideal.subset_span (by simp))
  rcases hk with rfl | rfl | rfl | rfl
  · exact h₁.pow_left_of_arcPoly h₂
  · exact h₃.pow_left_of_arcPoly h₄
  · exact h₃.pow_right_of_arcPoly h₄
  · exact h₁.pow_right_of_arcPoly h₂

/-! ### The resolution with a wide edge -/

/-- In the polynomial ring in four variables, `(n + 1) xₖⁿ` lies in the ideal generated by the
four entries `u₁`, `x₁ + x₂ - x₃ - x₄`, `u₂`, `x₁ x₂ - x₃ x₄` of the factorization of a wide
edge: it is, up to sign, the partial derivative of the potential in the variable `xₖ`. -/
theorem natCast_succ_mul_X_pow_mem_span_generic (n : ℕ) (k : Fin 4) :
    ((n + 1 : ℕ) : MvPolynomial (Fin 4) ℚ) * MvPolynomial.X k ^ n ∈
      Ideal.span {wideEdgeU₁ n (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) (MvPolynomial.X 1)
          (MvPolynomial.X 2) (MvPolynomial.X 3),
        (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) + MvPolynomial.X 1 - MvPolynomial.X 2
          - MvPolynomial.X 3,
        wideEdgeU₂ n (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) (MvPolynomial.X 1)
          (MvPolynomial.X 2) (MvPolynomial.X 3),
        (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) * MvPolynomial.X 1
          - MvPolynomial.X 2 * MvPolynomial.X 3} := by
  set I := Ideal.span {wideEdgeU₁ n (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) (MvPolynomial.X 1)
          (MvPolynomial.X 2) (MvPolynomial.X 3),
        (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) + MvPolynomial.X 1 - MvPolynomial.X 2
          - MvPolynomial.X 3,
        wideEdgeU₂ n (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) (MvPolynomial.X 1)
          (MvPolynomial.X 2) (MvPolynomial.X 3),
        (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) * MvPolynomial.X 1
          - MvPolynomial.X 2 * MvPolynomial.X 3} with hI
  have hu₁ : wideEdgeU₁ n (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) (MvPolynomial.X 1)
      (MvPolynomial.X 2) (MvPolynomial.X 3) ∈ I := Ideal.subset_span (by simp)
  have hc₁ : (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) + MvPolynomial.X 1 - MvPolynomial.X 2
      - MvPolynomial.X 3 ∈ I := Ideal.subset_span (by simp)
  have hu₂ : wideEdgeU₂ n (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) (MvPolynomial.X 1)
      (MvPolynomial.X 2) (MvPolynomial.X 3) ∈ I := Ideal.subset_span (by simp)
  have hc₂ : (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) * MvPolynomial.X 1
      - MvPolynomial.X 2 * MvPolynomial.X 3 ∈ I := Ideal.subset_span (by simp)
  have hL : MvPolynomial.pderiv k
      (wideEdgeU₁ n (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) (MvPolynomial.X 1)
          (MvPolynomial.X 2) (MvPolynomial.X 3)
        * (MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.X 2 - MvPolynomial.X 3)
      + wideEdgeU₂ n (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) (MvPolynomial.X 1)
          (MvPolynomial.X 2) (MvPolynomial.X 3)
        * (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 * MvPolynomial.X 3)) ∈ I := by
    rw [map_add, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul]
    exact I.add_mem (I.add_mem (I.mul_mem_right _ hu₁) (I.mul_mem_right _ hc₁))
      (I.add_mem (I.mul_mem_right _ hu₂) (I.mul_mem_right _ hc₂))
  rw [wideEdge_potential] at hL
  have hR : ∃ ε : MvPolynomial (Fin 4) ℚ, ε * ε = 1 ∧
      MvPolynomial.pderiv k ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) ^ (n + 1)
        + MvPolynomial.X 1 ^ (n + 1) - MvPolynomial.X 2 ^ (n + 1) - MvPolynomial.X 3 ^ (n + 1))
        = ε * (((n + 1 : ℕ) : MvPolynomial (Fin 4) ℚ) * MvPolynomial.X k ^ n) := by
    fin_cases k
    · refine ⟨1, one_mul 1, ?_⟩
      simp [Derivation.leibniz_pow, MvPolynomial.pderiv_X]
    · refine ⟨1, one_mul 1, ?_⟩
      simp [Derivation.leibniz_pow, MvPolynomial.pderiv_X]
    · refine ⟨-1, by ring, ?_⟩
      simp [Derivation.leibniz_pow, MvPolynomial.pderiv_X]
    · refine ⟨-1, by ring, ?_⟩
      simp [Derivation.leibniz_pow, MvPolynomial.pderiv_X]
  obtain ⟨ε, hε, hR⟩ := hR
  rw [hR] at hL
  have e : ((n + 1 : ℕ) : MvPolynomial (Fin 4) ℚ) * MvPolynomial.X k ^ n
      = ε * (ε * (((n + 1 : ℕ) : MvPolynomial (Fin 4) ℚ) * MvPolynomial.X k ^ n)) := by
    rw [← mul_assoc, hε, one_mul]
  rw [e]
  exact I.mul_mem_left ε hL

/-- At four marks `i₁`, `i₂`, `i₃`, `i₄`, which may coincide, `(n + 1) xⁿ` lies in the ideal
generated by the four entries of the factorization of a wide edge, for `x` the variable at each
of the four marks. -/
theorem natCast_succ_mul_X_pow_mem_span (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (k : Fin 4) :
    ((n + 1 : ℕ) : MvPolynomial ι ℚ) * MvPolynomial.X (![i₁, i₂, i₃, i₄] k) ^ n ∈
      Ideal.span {wideEdgeU₁ n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
          (MvPolynomial.X i₃) (MvPolynomial.X i₄),
        (MvPolynomial.X i₁ : MvPolynomial ι ℚ) + MvPolynomial.X i₂ - MvPolynomial.X i₃
          - MvPolynomial.X i₄,
        wideEdgeU₂ n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
          (MvPolynomial.X i₃) (MvPolynomial.X i₄),
        (MvPolynomial.X i₁ : MvPolynomial ι ℚ) * MvPolynomial.X i₂
          - MvPolynomial.X i₃ * MvPolynomial.X i₄} := by
  have hX : ∀ j, fourVariables i₁ i₂ i₃ i₄ (MvPolynomial.X j)
      = MvPolynomial.X (![i₁, i₂, i₃, i₄] j) := fun j => by
    simp [fourVariables]
  have h := Ideal.mem_map_of_mem (fourVariables i₁ i₂ i₃ i₄)
    (natCast_succ_mul_X_pow_mem_span_generic n k)
  rw [Ideal.map_span] at h
  simpa only [Set.image_insert_eq, Set.image_singleton, map_wideEdgeU₁, map_wideEdgeU₂, map_add,
    map_sub, map_mul, map_pow, map_natCast, hX, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] using h

/-- On the factorization of the resolution of a crossing with a wide edge, the multiplication by
the `n`-th power of the variable at each of the four marks is homotopic to zero. -/
theorem isNullHomotopic_resolutionOne (n : ℕ) (i₁ i₂ i₃ i₄ k : ι)
    (hk : k = i₁ ∨ k = i₂ ∨ k = i₃ ∨ k = i₄) :
    (resolutionOne n i₁ i₂ i₃ i₄).IsNullHomotopic (MvPolynomial.X k ^ n) := by
  have key : ∀ j : Fin 4, (resolutionOne n i₁ i₂ i₃ i₄).IsNullHomotopic
      (MvPolynomial.X (![i₁, i₂, i₃, i₄] j) ^ n) := fun j =>
    GradedFactorization.IsNullHomotopic.of_natCast_succ_mul n
      (GradedFactorization.IsNullHomotopic.gradingShift
        ((GradedFactorization.mem_nullHomotopicIdeal _ _).mp
          (GradedFactorization.span_le_nullHomotopicIdeal_ofMatrix _ _ _ _ rfl (by ring)
            (natCast_succ_mul_X_pow_mem_span n i₁ i₂ i₃ i₄ j))) (-1))
  rcases hk with rfl | rfl | rfl | rfl
  · exact key 0
  · exact key 1
  · exact key 2
  · exact key 3

end KhovanovRozansky
