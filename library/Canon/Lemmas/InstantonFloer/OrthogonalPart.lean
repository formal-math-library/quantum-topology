/-
The orthogonal part of an endomorphism of a 4-dimensional Euclidean space.
-/
import Canon.InstantonFloer.Cobordism

/-!
# The orthogonal part of an almost complex structure

The 2-form of an orthogonal almost complex structure that induces the orientation is self-dual, so
that the structure is its own orthogonal part.  On the end of a cobordism it is also the orthogonal
part of the endomorphism that carries `∂/∂t` to its vector field.

## Main results

* `dualMatrix_mul_eq`: the 2-form is self-dual.
* `orthogonalPart_eq`: an orthogonal almost complex structure is its orthogonal part.
* `selfDualEnd_timeTo`: the structure of a vector field.
-/

open Matrix
open scoped Quaternion

noncomputable section

namespace SingularInstanton

/-- The Pfaffian of a skew matrix. -/
def pfaffian (ω : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := ω 0 1 * ω 2 3 - ω 0 2 * ω 1 3 + ω 0 3 * ω 1 2

theorem dualMatrix_mul {ω : Matrix (Fin 4) (Fin 4) ℝ} (h : ωᵀ = -ω) :
    dualMatrix ω * ω = -pfaffian ω • 1 := by
  have hs (i j) : ω j i = -ω i j := congrFun (congrFun h i) j
  have h0 (i) : ω i i = 0 := by linarith [hs i i]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dualMatrix, pfaffian, Matrix.mul_apply, Fin.sum_univ_four,
    h0, hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3] <;> ring

theorem det_eq_pfaffian_sq {ω : Matrix (Fin 4) (Fin 4) ℝ} (h : ωᵀ = -ω) :
    ω.det = pfaffian ω ^ 2 := by
  have hs (i j) : ω j i = -ω i j := congrFun (congrFun h i) j
  have h0 (i) : ω i i = 0 := by linarith [hs i i]
  have e1 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  have e2 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
  have e3 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, pfaffian, h0,
    hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3, e1, e2, e3]
  ring

/-- The Pfaffian on four vectors. -/
theorem pfaffian_mul_det {ω : Matrix (Fin 4) (Fin 4) ℝ} (h : ωᵀ = -ω) (a b c d : Fin 4 → ℝ) :
    pfaffian ω * (Matrix.of ![a, b, c, d]).det =
      (a ⬝ᵥ ω *ᵥ b) * (c ⬝ᵥ ω *ᵥ d) - (a ⬝ᵥ ω *ᵥ c) * (b ⬝ᵥ ω *ᵥ d) +
        (a ⬝ᵥ ω *ᵥ d) * (b ⬝ᵥ ω *ᵥ c) := by
  have hs (i j) : ω j i = -ω i j := congrFun (congrFun h i) j
  have h0 (i) : ω i i = 0 := by linarith [hs i i]
  have e1 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  have e2 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
  have e3 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, pfaffian, h0, Matrix.mulVec, dotProduct,
    hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3, e1, e2, e3]
  ring

variable {G J : Matrix (Fin 4) (Fin 4) ℝ}

/-- The 2-form of an orthogonal almost complex structure is skew. -/
theorem transpose_mul_eq_neg (hG : G.PosDef) (hJ : J * J = -1) (ho : Jᵀ * G * J = G) :
    (G * J)ᵀ = -(G * J) := by
  have h1 := congrArg (· * J) ho
  simp only [Matrix.mul_assoc, hJ, Matrix.mul_neg, Matrix.mul_one] at h1
  rw [transpose_mul, isHermitian_iff_isSymm.1 hG.1, ← h1, neg_neg]

/-- The Pfaffian of the 2-form of an orthogonal almost complex structure which induces the
orientation is positive. -/
theorem pfaffian_pos (hG : G.PosDef) (hJ : J * J = -1) (hp : IsPositive J) (ho : Jᵀ * G * J = G) :
    0 < pfaffian (G * J) := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    Matrix.toLin' (Matrix.of ![Pi.single 0 1 ᵥ* G, Pi.single 0 1 ᵥ* (G * J)])
  obtain ⟨c, hc, hc0⟩ := (LinearMap.ker L).ne_bot_iff.1
    (LinearMap.ker_ne_bot_of_finrank_lt (by simp))
  have h1 : Pi.single 0 1 ⬝ᵥ G *ᵥ c = 0 := by
    rw [dotProduct_mulVec]
    exact congrFun hc 0
  have h2 : Pi.single 0 1 ⬝ᵥ (G * J) *ᵥ c = 0 := by
    rw [dotProduct_mulVec]
    exact congrFun hc 1
  have h3 (b : Fin 4 → ℝ) : (G * J) *ᵥ (J *ᵥ b) = -(G *ᵥ b) := by
    rw [mulVec_mulVec, Matrix.mul_assoc, hJ]
    simp [neg_mulVec]
  have h4 := pfaffian_mul_det (transpose_mul_eq_neg hG hJ ho) (Pi.single 0 1)
    (J *ᵥ Pi.single 0 1) c (J *ᵥ c)
  simp only [h2, h3, dotProduct_neg, h1] at h4
  have h5 : 0 < Pi.single 0 1 ⬝ᵥ G *ᵥ Pi.single 0 1 := by
    simpa using hG.dotProduct_mulVec_pos (x := Pi.single 0 1) (by simp)
  have h6 : 0 < c ⬝ᵥ G *ᵥ c := by simpa using hG.dotProduct_mulVec_pos hc0
  have h7 : 0 < pfaffian (G * J) *
      (Matrix.of ![Pi.single 0 1, J *ᵥ Pi.single 0 1, c, J *ᵥ c]).det := by
    rw [h4]
    nlinarith [mul_pos h5 h6]
  exact pos_of_mul_pos_left h7 (hp c)

/-- **The 2-form of an orthogonal almost complex structure** which induces the orientation is
self-dual. -/
theorem dualMatrix_mul_eq (hG : G.PosDef) (hJ : J * J = -1) (hp : IsPositive J)
    (ho : Jᵀ * G * J = G) : dualMatrix (G * J) * G = Real.sqrt G.det • J := by
  have h1 := transpose_mul_eq_neg hG hJ ho
  have h2 := pfaffian_pos hG hJ hp ho
  have h3 := det_eq_pfaffian_sq h1
  rw [det_mul] at h3
  have h4 : J.det ^ 2 = 1 := by
    have h5 := congrArg Matrix.det hJ
    rw [det_mul, det_neg, det_one] at h5
    rw [pow_two, h5]
    norm_num
  have h5 : J.det = 1 := by
    nlinarith [hG.det_pos, sq_nonneg (pfaffian (G * J))]
  have h6 : Real.sqrt G.det = pfaffian (G * J) := by
    rw [h5, mul_one] at h3
    rw [h3, Real.sqrt_sq h2.le]
  have h7 := congrArg (· * J) (dualMatrix_mul h1)
  simp only [Matrix.mul_assoc, hJ, Matrix.mul_neg, Matrix.mul_one, neg_smul, Matrix.neg_mul,
    Matrix.smul_mul, Matrix.one_mul] at h7
  rw [h6]
  exact neg_injective h7

/-- The dual of a combination. -/
theorem dualMatrix_add (a b : ℝ) (ω η : Matrix (Fin 4) (Fin 4) ℝ) :
    dualMatrix (a • ω + b • η) = a • dualMatrix ω + b • dualMatrix η := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dualMatrix]

/-- The self-dual part of a combination. -/
theorem selfDualEnd_add (G : Matrix (Fin 4) (Fin 4) ℝ) (a b : ℝ) (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    selfDualEnd G (a • A + b • B) = a • selfDualEnd G A + b • selfDualEnd G B := by
  have h : G * (a • A + b • B) - (G * (a • A + b • B))ᵀ =
      a • (G * A - (G * A)ᵀ) + b • (G * B - (G * B)ᵀ) := by
    simp only [Matrix.mul_add, Matrix.mul_smul, transpose_add, transpose_smul, smul_sub]
    abel
  rw [selfDualEnd, h, dualMatrix_add, selfDualEnd, selfDualEnd]
  generalize G * A - (G * A)ᵀ = X
  generalize G * B - (G * B)ᵀ = Y
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul, smul_add,
    smul_comm a (Real.sqrt G.det)⁻¹, smul_comm b (Real.sqrt G.det)⁻¹]
  abel

/-- The self-dual part of an orthogonal almost complex structure. -/
theorem selfDualEnd_eq (hG : G.PosDef) (hJ : J * J = -1) (hp : IsPositive J)
    (ho : Jᵀ * G * J = G) : selfDualEnd G J = (4 : ℝ) • J := by
  have h1 : G * J - (G * J)ᵀ = (2 : ℝ) • (G * J) := by
    rw [transpose_mul_eq_neg hG hJ ho, sub_neg_eq_add, two_smul]
  have h2 : dualMatrix ((2 : ℝ) • (G * J)) = (2 : ℝ) • dualMatrix (G * J) := by
    simpa using dualMatrix_add 2 0 (G * J) 0
  have h3 : (0 : ℝ) < Real.sqrt G.det := Real.sqrt_pos.2 hG.det_pos
  rw [selfDualEnd, h1, h2, Matrix.smul_mul, dualMatrix_mul_eq hG hJ hp ho, Matrix.mul_smul,
    ← Matrix.mul_assoc, nonsing_inv_mul _ hG.det_pos.ne'.isUnit, Matrix.one_mul, smul_smul,
    smul_smul, ← add_smul]
  congr 1
  field_simp
  norm_num

/-- The orthogonal part, from the self-dual part. -/
theorem orthogonalPart_eq_of_selfDualEnd {A : Matrix (Fin 4) (Fin 4) ℝ} {s : ℝ} (hs : 0 < s)
    (hJ : J * J = -1) (h : selfDualEnd G A = s • J) : orthogonalPart G A = J := by
  have h5 : Real.sqrt (-(s • J * s • J) 0 0) = s := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hJ, show -(s • s •
      (-1 : Matrix (Fin 4) (Fin 4) ℝ)) 0 0 = s ^ 2 by simp [pow_two], Real.sqrt_sq hs.le]
  rw [orthogonalPart, h, h5, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

/-- **An orthogonal almost complex structure** which induces the orientation is its orthogonal
part. -/
theorem orthogonalPart_eq (hG : G.PosDef) (hJ : J * J = -1) (hp : IsPositive J)
    (ho : Jᵀ * G * J = G) : orthogonalPart G J = J :=
  orthogonalPart_eq_of_selfDualEnd (by norm_num) hJ (selfDualEnd_eq hG hJ hp ho)

/-- A self-dual 2-form for a product metric is determined by its contraction with `∂/∂t`. -/
theorem smul_add_eq_of_selfDual {g : Matrix (Fin 3) (Fin 3) ℝ} {Ω W : Matrix (Fin 4) (Fin 4) ℝ}
    {s r : ℝ} (hΩ : Ωᵀ = -Ω) (hW : Wᵀ = -W) (hW' : ∀ k l : Fin 3, W k.succ l.succ = 0)
    (h0 : ∀ k : Fin 3, Ω k.succ 0 = r * W k.succ 0)
    (hR : productGram g * (dualMatrix Ω * productGram g) = s • Ω) :
    r • (s • W + productGram g * (dualMatrix W * productGram g)) = s • Ω := by
  have hs (i j) : Ω j i = -Ω i j := congrFun (congrFun hΩ i) j
  have hw (i j) : W j i = -W i j := congrFun (congrFun hW i) j
  have h00 : Ω 0 0 = 0 := by linarith [hs 0 0]
  have w00 : W 0 0 = 0 := by linarith [hw 0 0]
  have h0' (k : Fin 3) : Ω 0 k.succ = r * W 0 k.succ := by
    rw [hs k.succ 0, hw k.succ 0, h0]
    ring
  have hd (k l : Fin 3) : dualMatrix Ω k.succ l.succ = r * dualMatrix W k.succ l.succ := by
    have a0 := h0 0
    have a1 := h0 1
    have a2 := h0 2
    have b0 := h0' 0
    have b1 := h0' 1
    have b2 := h0' 2
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (2 : Fin 3).succ = 3 from rfl] at a0 a1 a2 b0 b1 b2
    fin_cases k <;> fin_cases l <;>
      simp [dualMatrix, a0, a1, a2, b0, b1, b2, show (2 : Fin 3).succ = 3 from rfl]
  have hd0 (k : Fin 3) : dualMatrix W 0 k.succ = 0 := by
    have := hW'
    fin_cases k
    · exact hW' 1 2
    · exact hW' 2 0
    · exact hW' 0 1
  have hd0' (k : Fin 3) : dualMatrix W k.succ 0 = 0 := by
    fin_cases k
    · exact hW' 2 1
    · exact hW' 0 2
    · exact hW' 1 0
  have hd00 : dualMatrix W 0 0 = 0 := rfl
  have p0 (k : Fin 3) : productGram g 0 k.succ = 0 := rfl
  have p0' (k : Fin 3) : productGram g k.succ 0 = 0 := rfl
  ext μ ν
  have hR' := congrFun (congrFun hR μ) ν
  refine Fin.cases ?_ (fun k ↦ ?_) μ <;> refine Fin.cases ?_ (fun l ↦ ?_) ν
  · simp [Matrix.mul_apply, Fin.sum_univ_succ (n := 3), p0, p0', hd00, w00, h00]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ (n := 3), p0, hd0, h0', mul_left_comm]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ (n := 3), p0', hd0', h0, mul_left_comm]
  · have hR' := congrFun (congrFun hR k.succ) l.succ
    rw [← hR']
    simp only [Matrix.smul_apply, Matrix.add_apply, hW', mul_zero, zero_add, smul_eq_mul,
      Matrix.mul_apply, Fin.sum_univ_succ (n := 3), p0, p0', hd, Finset.mul_sum,
      zero_mul, Finset.sum_const_zero]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The self-dual part of the endomorphism that carries `∂/∂t` to a vector field is that of the
orthogonal almost complex structure of the field, on the end of a cobordism. -/
theorem selfDualEnd_timeTo {g : Matrix (Fin 3) (Fin 3) ℝ} (hG : (productGram g).PosDef)
    (hJ : J * J = -1) (hp : IsPositive J) (ho : Jᵀ * productGram g * J = productGram g)
    {v : Fin 3 → ℝ} {r : ℝ} (hr : 0 < r) (hv : ∀ k : Fin 3, J k.succ 0 = r * v k) :
    selfDualEnd (productGram g) (timeTo v) = r⁻¹ • J := by
  have h3 : (0 : ℝ) < Real.sqrt (productGram g).det := Real.sqrt_pos.2 hG.det_pos
  have hR := congrArg (productGram g * ·) (dualMatrix_mul_eq hG hJ hp ho)
  simp only [Matrix.mul_smul] at hR
  have ht (μ : Fin 4) (k : Fin 3) : timeTo v μ k.succ = 0 := by
    simp [timeTo, vecMulVec_apply, -Matrix.vecMulVec_cons]
  have ht0 : timeTo v 0 0 = 0 := by simp [timeTo, vecMulVec_apply]
  have ht1 (k : Fin 3) : timeTo v k.succ 0 = v k := by simp [timeTo, vecMulVec_apply]
  have key := smul_add_eq_of_selfDual (W := productGram g * timeTo v - (productGram g * timeTo v)ᵀ)
    (r := r) (transpose_mul_eq_neg hG hJ ho) (by simp)
    (fun k l ↦ by simp [Matrix.mul_apply, ht]) (fun k ↦ ?_) hR
  · have h4 := congrArg ((productGram g)⁻¹ * ·) key
    have h5 (X : Matrix (Fin 4) (Fin 4) ℝ) : (productGram g)⁻¹ * (productGram g * X) = X := by
      rw [← Matrix.mul_assoc, nonsing_inv_mul _ hG.det_pos.ne'.isUnit, Matrix.one_mul]
    simp only [Matrix.mul_smul, Matrix.mul_add, h5] at h4
    rw [selfDualEnd, ← (smul_right_injective _ (mul_pos hr h3).ne').eq_iff]
    simp only [mul_smul, smul_add, smul_inv_smul₀ h3.ne']
    rw [← smul_add, h4, smul_comm r, smul_inv_smul₀ hr.ne']
  · rw [Matrix.sub_apply, transpose_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Fin.sum_univ_succ (n := 3), ht, ht0, ht1, hv]
    simp [productGram, Finset.mul_sum, mul_left_comm]

end SingularInstanton
