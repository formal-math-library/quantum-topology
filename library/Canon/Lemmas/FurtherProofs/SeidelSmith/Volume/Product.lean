import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.Fibre

/-!
# Volume forms of products

The product of the polynomial of a point of a smaller slice with a linear polynomial of matrices is
a point of the next slice.  The volume form of its fibre is a constant times the product of that of
the smaller fibre and a form in the matrices.
-/

open Matrix Module Polynomial SymplecticKhovanov

noncomputable section

namespace FurtherProofs.SeidelSmith

variable {n k : ℕ} {e : ℂ} {μ : Matrix (Fin 2) (Fin 2) ℂ}

/-- The polarised determinant of products with one matrix on the right. -/
theorem mixedDet_mul_mul (A B L : Matrix (Fin 2) (Fin 2) ℂ[X]) :
    mixedDet (A * L) (B * L) = mixedDet A B * L.det := by
  simp only [mixedDet, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

/-- The polarised determinant of products with one matrix on the left, less a multiple of the right
factor. -/
theorem mixedDet_mul_left (A L M : Matrix (Fin 2) (Fin 2) ℂ[X]) (s : ℂ[X]) :
    mixedDet (A * L) (A * M - s • L) = A.det * mixedDet L M - s * mixedDet A 1 * L.det := by
  simp [mixedDet, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

/-- The differential of the adjoint quotient as a vector of coefficients. -/
theorem fderiv_adjointQuotient_eq_toFn (y v : Slice n) : fderiv ℂ (adjointQuotient n) y v =
    toFn (2 * n - 1) (-mixedDet (blockPolynomial y) (tail v)) := funext fun i => by
  rw [fderiv_adjointQuotient_apply]
  exact (coeff_neg _ _).symm

/-- The differential of the adjoint quotient as a polynomial. -/
theorem ofFn_fderiv_adjointQuotient (hn : 1 ≤ n) (y v : Slice n) :
    ofFn (2 * n - 1) (fderiv ℂ (adjointQuotient n) y v) =
      -mixedDet (blockPolynomial y) (tail v) := by
  rw [fderiv_adjointQuotient_eq_toFn]
  refine ofFn_comp_toFn_eq_id_of_natDegree_lt ?_
  rw [natDegree_neg]
  rcases eq_or_ne (mixedDet (blockPolynomial y) (tail v)) 0 with h | h
  · rw [h, natDegree_zero]
    omega
  · exact (natDegree_lt_iff_degree_lt h).2 (degree_mixedDet_tail_lt hn y v)

/-- The vectors of the smaller slice in a product. -/
theorem fderiv_adjointQuotient_linearDivision {Q : Slice (k + 1)} {y : Slice (k + 2)}
    (hy : blockPolynomial y = shifted e Q * ((X - C e) • 1 - C.mapMatrix μ)) (v : Slice (k + 1)) :
    fderiv ℂ (adjointQuotient (k + 2)) y (linearDivision (k + 1) e μ (v, 0)) =
      quadraticDivision (2 * (k + 1) - 1) (e / (k + 1 : ℕ)) ((X - C e) • 1 - C.mapMatrix μ).det
        (fderiv ℂ (adjointQuotient (k + 1)) Q v, 0) := by
  have h1 : tail (linearDivision (k + 1) e μ (v, 0)) =
      shiftedTail (e / (k + 1 : ℕ)) v * ((X - C e) • 1 - C.mapMatrix μ) := by
    rw [tail_linearDivision (by omega), map_zero, add_zero]
  have h2 : taylor (e / (k + 1 : ℕ)) (mixedDet (blockPolynomial Q) (tail v)) =
      mixedDet (shifted e Q) (shiftedTail (e / (k + 1 : ℕ)) v) := by
    simp only [mixedDet, map_sub, map_add, taylor_mul]
    rfl
  rw [fderiv_adjointQuotient_eq_toFn, h1, hy, mixedDet_mul_mul, quadraticDivision_apply,
    ofFn_fderiv_adjointQuotient (by omega), map_neg (taylor _), h2, map_zero, add_zero, neg_mul]
  rfl

/-- The changes of a product `Q (x - e - μ)` in the second factor, less a multiple of this factor
that makes the trace vanish. -/
def factorVector (e : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ) (Q : Slice (k + 1)) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Slice (k + 2) where
  toFun M := sliceVector (k + 1) e (shifted e Q * C.mapMatrix M -
    (C (M.trace / 2) * (X - C e) ^ k) • ((X - C e) • 1 - C.mapMatrix μ))
  map_add' M N := by
    rw [← map_add (sliceVector (k + 1) e), map_add C.mapMatrix, mul_add, Matrix.trace_add, add_div,
      C_add, add_mul, add_smul, sub_add_sub_comm]
  map_smul' a M := by
    have h : C.mapMatrix (a • M) = a • C.mapMatrix M := by
      ext1 i j
      exact C_mul.trans (smul_eq_C_mul a).symm
    rw [RingHom.id_apply, ← map_smul, h, Matrix.trace_smul, smul_eq_mul, mul_div_assoc, C_mul,
      Matrix.mul_smul, mul_assoc, ← smul_eq_C_mul, smul_assoc, ← smul_sub]

theorem tail_factorVector (e : ℂ) (μ M : Matrix (Fin 2) (Fin 2) ℂ) (Q : Slice (k + 1)) :
    tail (factorVector e μ Q M) = shifted e Q * C.mapMatrix M -
      (C (M.trace / 2) * (X - C e) ^ k) • ((X - C e) • 1 - C.mapMatrix μ) := by
  have hP := isMonicOfDegree_shifted (e := e) Q
  have hL : ∀ j, IsMonicOfDegree (j + 1) ((X - C e) ^ j •
      ((X - C e) • 1 - C.mapMatrix μ : Matrix (Fin 2) (Fin 2) ℂ[X])) := fun j => by
    induction j with
    | zero =>
      have h : IsMonicOfDegree 0 (1 : Matrix (Fin 2) (Fin 2) ℂ[X]) := by
        refine ⟨fun a b => ?_, fun a b => ?_⟩ <;> rw [Matrix.one_apply] <;> split_ifs <;> simp
      rw [pow_zero, one_smul, sub_eq_add_neg, ← map_neg]
      exact h.smul.add fun a b => degree_C_le.trans_lt (by simp)
    | succ j ih =>
      rw [pow_succ', mul_smul]
      exact ih.smul
  have h1 : ∀ a b, ((C (M.trace / 2) * (X - C e) ^ k) •
      ((X - C e) • 1 - C.mapMatrix μ : Matrix (Fin 2) (Fin 2) ℂ[X])) a b = C (M.trace / 2) *
        ((X - C e) ^ k • ((X - C e) • 1 - C.mapMatrix μ : Matrix (Fin 2) (Fin 2) ℂ[X])) a b :=
    fun a b => by rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
  have h2 : ∀ {p : ℂ[X]}, p.natDegree ≤ k + 1 → p.degree < ((k + 1 + 1 : ℕ) : WithBot ℕ) :=
    fun h => (natDegree_le_iff_degree_le.1 h).trans_lt (Nat.cast_lt.2 (Nat.lt_succ_self _))
  have h3 : ∀ a b, (shifted e Q * C.mapMatrix M) a b = shifted e Q a 0 * C (M 0 b) +
      shifted e Q a 1 * C (M 1 b) := fun a b => by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    rfl
  refine tail_sliceVector (fun a b => ?_) ?_
  · rw [Matrix.sub_apply, h1]
    exact (degree_sub_le _ _).trans_lt (max_lt
      (degree_mul_mapMatrix_C_lt (fun a b => h2 (hP.natDegree_le a b)) a b)
      (h2 ((natDegree_C_mul_le _ _).trans ((hL k).natDegree_le a b))))
  · rw [Matrix.trace_fin_two, Matrix.sub_apply, Matrix.sub_apply, h1, h1, h3, h3]
    simp only [coeff_add, coeff_sub, coeff_mul_C, coeff_C_mul, hP.coeff_eq, (hL k).coeff_eq,
      Matrix.trace_fin_two]
    simp
    ring

section Pair

variable {t : ℂ} {N : Matrix (Fin 2) (Fin 2) ℂ} {Q : Slice (k + 1)}

/-- The remainder of the division by `x - e - t N`, for `N ^ 2 = 1`, by the values at `e ± t`. -/
def pairRemainder (e t : ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ) :
    Slice (k + 2) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (LinearMap.mulRight ℂ (1 + N) ∘ₗ (leval (e + t)).mapMatrix +
    LinearMap.mulRight ℂ (1 - N) ∘ₗ (leval (e - t)).mapMatrix) ∘ₗ tail

theorem pairRemainder_apply (y : Slice (k + 2)) : pairRemainder e t N y =
    (1 / 2 : ℂ) • (value (e + t) (tail y) * (1 + N) + value (e - t) (tail y) * (1 - N)) :=
  rfl

/-- The values of the divisor. -/
theorem value_mul_one_add (hN : N * N = 1) :
    value (e + t) ((X - C e) • 1 - C.mapMatrix (t • N)) * (1 + N) = 0 ∧
      value (e - t) ((X - C e) • 1 - C.mapMatrix (t • N)) * (1 - N) = 0 := by
  have h : ∀ d, value d ((X - C e) • 1 - C.mapMatrix (t • N)) = (d - e) • 1 - t • N := fun d => by
    ext i j
    by_cases h : i = j <;> simp [value, h]
  rw [h, h, add_sub_cancel_left, sub_sub_cancel_left]
  constructor
  · rw [← smul_sub, Matrix.smul_mul, sub_mul, one_mul, mul_add, mul_one, hN, add_comm, sub_self,
      smul_zero]
  · rw [neg_smul, ← neg_add', ← smul_add, Matrix.neg_mul, Matrix.smul_mul, add_mul, one_mul,
      mul_sub, mul_one, hN, sub_add_sub_cancel, sub_self, smul_zero, neg_zero]

theorem pairRemainder_linearDivision (hN : N * N = 1)
    (z : Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ) :
    pairRemainder e t N (linearDivision (k + 1) e (t • N) z) = z.2 := by
  obtain ⟨h1, h2⟩ := value_mul_one_add (e := e) (t := t) hN
  rw [pairRemainder_apply, tail_linearDivision (by omega)]
  have h3 : ∀ d (A B : Matrix (Fin 2) (Fin 2) ℂ[X]), value d (A + B) = value d A + value d B :=
    fun d => map_add _
  rw [h3, h3, value_mul, value_mul, value_mapMatrix_C, value_mapMatrix_C, add_mul, add_mul,
    Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, mul_zero, zero_add, mul_zero, zero_add, ← mul_add,
    add_add_sub_cancel, mul_add, mul_one, ← two_smul ℂ, smul_smul]
  norm_num

theorem pairRemainder_factorVector (hN : N * N = 1) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    pairRemainder e t N (factorVector e (t • N) Q M) =
      (1 / 2 : ℂ) • (value (e + t) (shifted e Q) * M * (1 + N) +
        value (e - t) (shifted e Q) * M * (1 - N)) := by
  obtain ⟨h1, h2⟩ := value_mul_one_add (e := e) (t := t) hN
  have h3 : ∀ d (A B : Matrix (Fin 2) (Fin 2) ℂ[X]), value d (A - B) = value d A - value d B :=
    fun d => map_sub _
  have h4 : ∀ d (p : ℂ[X]) (A : Matrix (Fin 2) (Fin 2) ℂ[X]),
      value d (p • A) = p.eval d • value d A := fun d p A => by
    ext i j
    exact eval_mul
  rw [pairRemainder_apply, tail_factorVector, h3, h3, h4, h4, sub_mul, sub_mul, Matrix.smul_mul,
    Matrix.smul_mul, h1, h2, smul_zero, smul_zero, sub_zero, sub_zero, value_mul, value_mul,
    value_mapMatrix_C, value_mapMatrix_C]

/-- The coordinates in which the volume form is a product. -/
def productMap (e : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ) (Q : Slice (k + 1)) :
    Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Slice (k + 2) :=
  (linearDivision (k + 1) e μ ∘ₗ .inl ℂ _ _).coprod (factorVector e μ Q)

theorem productMap_apply (e : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ) (Q : Slice (k + 1))
    (z : Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ) : productMap e μ Q z =
      linearDivision (k + 1) e μ (z.1, 0) + factorVector e μ Q z.2 :=
  rfl

theorem sliceDet_productMap (hN : N.trace = 0) (h : N * N = 1) :
    sliceDet (productMap e (t • N) Q) = (shifted e Q).det.eval (e + t) *
      (shifted e Q).det.eval (e - t) * sliceDet (linearDivision (k + 1) 0 0) := by
  have h1 : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      (1 / 2 : ℂ) • (A + B) + (1 / 2 : ℂ) • (A - B) = A := fun A B => by
    module
  have h2 : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      (1 / 2 : ℂ) • (A + B) - (1 / 2 : ℂ) • (A - B) = B := fun A B => by
    module
  rw [sliceDet_eq_det_mul (pairRemainder_linearDivision (e := e) (t := t) h)
    (fun v => by simp [productMap]), det_mul_add_mul_mul
      (A := (1 / 2 : ℂ) • (value (e + t) (shifted e Q) + value (e - t) (shifted e Q)))
      (B := (1 / 2 : ℂ) • (value (e + t) (shifted e Q) - value (e - t) (shifted e Q))) hN h
    fun M => ?_, h1, h2, det_value, det_value]
  have h3 : productMap e (t • N) Q (0, M) = factorVector e (t • N) Q M :=
    (congrArg (· + _) (map_zero (linearDivision (k + 1) e (t • N)))).trans (zero_add _)
  change pairRemainder e t N (productMap e (t • N) Q (0, M)) = _
  rw [h3, pairRemainder_factorVector h]
  simp only [Matrix.smul_mul, add_mul, sub_mul, mul_add, mul_sub, mul_one]
  module

/-- The remainder of the division by `(x - e) ^ 2 - t ^ 2`, by the values at `e ± t`. -/
def quadraticRemainder (n : ℕ) (e t : ℂ) : (Fin (n + 2) → ℂ) →ₗ[ℂ] Fin 2 → ℂ :=
  LinearMap.pi ![leval (e + t) - ((e + t) / (2 * t)) • (leval (e + t) - leval (e - t)),
    (1 / (2 * t)) • (leval (e + t) - leval (e - t))] ∘ₗ ofFn (n + 2)

/-- The determinant of the divisor. -/
theorem det_divisor (hN : N.trace = 0) (h : N * N = 1) :
    ((X - C e) • 1 - C.mapMatrix (t • N) : Matrix (Fin 2) (Fin 2) ℂ[X]).det =
      (X - C (e + t)) * (X - C (e - t)) := by
  have h1 : N.det = -1 := by
    have h2 := congrFun (congrFun h 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h2
    rw [Matrix.trace_fin_two] at hN
    rw [Matrix.det_fin_two]
    linear_combination N 0 0 * hN - h2
  rw [sub_eq_add_neg, ← map_neg, det_smul_one_add, trace_mapMatrix_C, ← RingHom.map_det,
    Matrix.trace_neg, Matrix.trace_smul, hN, Matrix.det_neg, Matrix.det_smul, h1]
  simp only [smul_zero, neg_zero, C_0, mul_zero, add_zero, Fintype.card_fin, C_add, C_sub]
  simp
  ring

theorem quadraticRemainder_quadraticDivision (ht : t ≠ 0) (s : ℂ)
    (z : (Fin n → ℂ) × (Fin 2 → ℂ)) : quadraticRemainder n e t
      (quadraticDivision n s ((X - C (e + t)) * (X - C (e - t))) z) = z.2 := by
  have hd : ((X - C (e + t)) * (X - C (e - t))).natDegree = 2 := by
    rw [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C, natDegree_X_sub_C]
  have h1 : ∀ x, (ofFn 2 z.2).eval x = z.2 0 + z.2 1 * x := fun x => by
    rw [ofFn_eq_sum_monomial, eval_finsetSum, Fin.sum_univ_two]
    simp
  have h2 : ∀ x, (x = e + t ∨ x = e - t) → (ofFn (n + 2) (quadraticDivision n s
      ((X - C (e + t)) * (X - C (e - t))) z)).eval x = z.2 0 + z.2 1 * x := fun x hx => by
    rw [ofFn_quadraticDivision hd, eval_add, h1, eval_mul, eval_mul]
    rcases hx with rfl | rfl <;> simp
  funext i
  have h3 := h2 (e + t) (.inl rfl)
  have h4 := h2 (e - t) (.inr rfl)
  fin_cases i
  · change eval _ _ - (e + t) / (2 * t) * (eval _ _ - eval _ _) = z.2 0
    rw [h3, h4]
    field_simp
    ring
  · change 1 / (2 * t) * (eval _ _ - eval _ _) = z.2 1
    rw [h3, h4]
    field_simp
    ring

/-- The changes of the roots by the second factor. -/
theorem ofFn_fderiv_factorVector (hN : N.trace = 0) {y : Slice (k + 2)}
    (hy : blockPolynomial y = shifted e Q * ((X - C e) • 1 - C.mapMatrix (t • N)))
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ofFn (2 * (k + 2) - 1) (fderiv ℂ (adjointQuotient (k + 2)) y (factorVector e (t • N) Q M)) =
      -((shifted e Q).det * (C M.trace * (X - C e) + C (t * (N * M).trace)) -
        C (M.trace / 2) * (X - C e) ^ k * mixedDet (shifted e Q) 1 *
          ((X - C e) • 1 - C.mapMatrix (t • N) : Matrix (Fin 2) (Fin 2) ℂ[X]).det) := by
  rw [ofFn_fderiv_adjointQuotient (by omega), hy, tail_factorVector, mixedDet_mul_left]
  rw [Matrix.trace_fin_two] at hN
  refine congrArg Neg.neg (congrArg (_ * · - _) ?_)
  have h1 := congrArg (C : ℂ →+* ℂ[X]) hN
  rw [map_add, map_zero] at h1
  simp [mixedDet, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -C t * (C (M 0 0) + C (M 1 1)) * h1

/-- **The volume form of a product.** -/
theorem fibreVolume_productMap (hN : N.trace = 0) (h : N * N = 1) (ht : t ≠ 0) {y : Slice (k + 2)}
    (hy : blockPolynomial y = shifted e Q * ((X - C e) • 1 - C.mapMatrix (t • N)))
    (h0 : (shifted e Q).det.eval (e + t) ≠ 0 ∧ (shifted e Q).det.eval (e - t) ≠ 0)
    (hy' : Function.Surjective (fderiv ℂ (adjointQuotient (k + 2)) y))
    (hQ : Function.Surjective (fderiv ℂ (adjointQuotient (k + 1)) Q))
    {v : Fin (2 * (k + 1)) → Slice (k + 1)} {m : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ}
    (hv : ∀ i, fderiv ℂ (adjointQuotient (k + 1)) Q (v i) = 0)
    (hm : ∀ i, (m i).trace = 0 ∧ (N * m i).trace = 0) :
    quadraticDet (2 * (k + 1) - 1) * (2 * t) * fibreVolume (k + 2) y
        (Fin.append (fun i => productMap e (t • N) Q (v i, 0)) fun i =>
          productMap e (t • N) Q (0, m i)) =
      sliceDet (linearDivision (k + 1) 0 0) * (fibreVolume (k + 1) Q v *
        matrixBasis.det (Sum.elim m ![(1 / 2 : ℂ) • (1 + N), (1 / 2 : ℂ) • (1 - N)])) := by
  let p : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![(1 / 2 : ℂ) • (1 + N), (1 / 2 : ℂ) • (1 - N)]
  have hd := det_divisor (e := e) (t := t) hN h
  have h1 : ∀ M, productMap e (t • N) Q (0, M) = factorVector e (t • N) Q M := fun M =>
    (congrArg (· + _) (map_zero (linearDivision (k + 1) e (t • N)))).trans (zero_add _)
  have h2 : ∀ w, fderiv ℂ (adjointQuotient (k + 2)) y (productMap e (t • N) Q (w, 0)) =
      quadraticDivision (2 * (k + 1) - 1) (e / (k + 1 : ℕ)) ((X - C (e + t)) * (X - C (e - t)))
        (fderiv ℂ (adjointQuotient (k + 1)) Q w, 0) := fun w => by
    rw [productMap_apply, map_zero, add_zero, fderiv_adjointQuotient_linearDivision hy, hd]
  have h3 : ∀ M x, (x = e + t ∨ x = e - t) → (ofFn (2 * (k + 2) - 1) (fderiv ℂ
      (adjointQuotient (k + 2)) y (productMap e (t • N) Q (0, M)))).eval x =
        -((shifted e Q).det.eval x * (M.trace * (x - e) + t * (N * M).trace)) := fun M x hx => by
    have h4 : ((X - C (e + t)) * (X - C (e - t))).eval x = 0 := by
      rcases hx with rfl | rfl <;> simp
    rw [h1, ofFn_fderiv_factorVector hN hy, hd, eval_neg, eval_sub, eval_mul, eval_mul, h4]
    simp
  have h5 : ∀ i, fderiv ℂ (adjointQuotient (k + 2)) y (productMap e (t • N) Q (0, m i)) = 0 :=
    fun i => injective_ofFn _ (by
      rw [h1, ofFn_fderiv_factorVector hN hy, (hm i).1, (hm i).2]
      simp)
  choose w hw using fun i => hQ (Pi.single i 1)
  have h6 := det_mul_fibreVolume (Φ := productMap e (t • N) Q) hy' hQ (l := 0) hv
    (fun i => (h2 (v i)).trans (by rw [hv]; exact map_zero _)) h5 w p
  have h7 : (Pi.basisFun ℂ (Fin 2)).det (quadraticRemainder (2 * (k + 1) - 1) e t ∘ fun i =>
      fderiv ℂ (adjointQuotient (k + 2)) y (productMap e (t • N) Q (0, p i))) =
        2 * t * ((shifted e Q).det.eval (e + t) * (shifted e Q).det.eval (e - t)) := by
    have h7 : (p 0).trace = 1 ∧ (p 1).trace = 1 ∧ (N * p 0).trace = 1 ∧ (N * p 1).trace = -1 := by
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mul_smul, mul_add, mul_sub, h,
        mul_one, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, hN, Matrix.trace_one]
      norm_num
    have h8 : ∀ u, quadraticRemainder (2 * (k + 1) - 1) e t u 0 =
        (ofFn (2 * (k + 1) - 1 + 2) u).eval (e + t) - (e + t) / (2 * t) *
          ((ofFn (2 * (k + 1) - 1 + 2) u).eval (e + t) -
            (ofFn (2 * (k + 1) - 1 + 2) u).eval (e - t)) ∧
      quadraticRemainder (2 * (k + 1) - 1) e t u 1 = 1 / (2 * t) *
        ((ofFn (2 * (k + 1) - 1 + 2) u).eval (e + t) -
          (ofFn (2 * (k + 1) - 1 + 2) u).eval (e - t)) := fun u => ⟨rfl, rfl⟩
    have h9 : ∀ j, (ofFn (2 * (k + 1) - 1 + 2) (fderiv ℂ (adjointQuotient (k + 2)) y
        (productMap e (t • N) Q (0, p j)))).eval (e + t) = _ := fun j => h3 (p j) (e + t) (.inl rfl)
    have h10 : ∀ j, (ofFn (2 * (k + 1) - 1 + 2) (fderiv ℂ (adjointQuotient (k + 2)) y
        (productMap e (t • N) Q (0, p j)))).eval (e - t) = _ := fun j => h3 (p j) (e - t) (.inr rfl)
    rw [Basis.det_apply, Matrix.det_fin_two]
    change quadraticRemainder _ e t _ 0 * quadraticRemainder _ e t _ 1 -
      quadraticRemainder _ e t _ 0 * quadraticRemainder _ e t _ 1 = _
    rw [(h8 _).1, (h8 _).2, (h8 _).1, (h8 _).2, h9, h9, h10, h10, h7.1, h7.2.1, h7.2.2.1, h7.2.2.2]
    field_simp
    ring
  have h8 := det_append_quadraticDivision (N := 2 * (k + 1) - 1) (s := e / (k + 1 : ℕ))
    ((monic_X_sub_C (e + t)).mul (monic_X_sub_C (e - t))) (by
      rw [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C,
        natDegree_X_sub_C]) (quadraticRemainder_quadraticDivision ht _)
    (fun i => fderiv ℂ (adjointQuotient (k + 1)) Q (w i))
    fun i => fderiv ℂ (adjointQuotient (k + 2)) y (productMap e (t • N) Q (0, p i))
  have h9 : (Pi.basisFun ℂ (Fin (2 * (k + 1) - 1))).det
      (fun i => fderiv ℂ (adjointQuotient (k + 1)) Q (w i)) = 1 := by
    rw [← (Pi.basisFun ℂ (Fin (2 * (k + 1) - 1))).det_self]
    exact congrArg _ (funext fun i => (hw i).trans (Pi.basisFun_apply _ _ _).symm)
  rw [sliceDet_productMap hN h, Function.comp_def, h9, one_mul] at h6
  refine mul_left_cancel₀ (mul_ne_zero h0.1 h0.2) (Eq.trans ?_ (h6.trans (mul_assoc _ _ _)))
  simp only [h2]
  rw [h8, h7, h9]
  simp only [Pi.zero_apply]
  ring

end Pair

end FurtherProofs.SeidelSmith
