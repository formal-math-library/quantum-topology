/-
Almost complex structures of a cobordism are products with self-dual two-forms.
-/
import Canon.InstantonFloer.CobordismSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndField
import Canon.Lemmas.FurtherProofs.SingularCobordism.Basic

/-!
# The two-form of an almost complex structure

An orthogonal almost complex structure `J` of `ℝ × S³` which induces the orientation defines the
two-form `g(u, J v)`.  It is self-dual of length one, and in an orthonormal frame the complex
structures of one-forms and of values are the product with it.

## Main definition

* `FurtherProofs.Orbifold.structureForm`: the two-form.

## Main results

* `FurtherProofs.Orbifold.productMatrix_almostComplex`: almost complex structures of four-space
  are products with two-forms.
* `FurtherProofs.Orbifold.productMatrix_structureForm`: the matrix of the two-form.
* `FurtherProofs.Orbifold.structureForm_eq`: the complex structures.
-/

open scoped Manifold ContDiff Matrix Quaternion
open SingularInstanton hiding symbolMatrix

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (IsCobordismReading component fieldForm formProduct productMatrix readPath
  readValue symbolMatrix symbolMatrix_mul_productMatrix)

/-- The self-dual two-form `g(u, J v)` of the almost complex structure `J`, in the orthonormal frame
of the matrices `R`. -/
def structureForm {X : Type*} (G R J : Gram4) (r : X → ℝ × ℍ[ℝ]) (x : X) :
    PiLp 2 fun _ : Fin 3 => ℝ :=
  WithLp.toLp 2 fun i => (R (r x).1 (r x).2 * G (r x).1 (r x).2 * J (r x).1 (r x).2 *
    (R (r x).1 (r x).2)ᵀ) 0 i.succ

section Algebra

/-- A skew complex structure of four-space which is positive is the product with a self-dual
two-form. -/
private theorem eq_neg_productMatrix {M : Matrix (Fin 4) (Fin 4) ℝ} (h1 : Mᵀ = -M)
    (h2 : M * M = -1) (h3 : 0 ≤ M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2) :
    M = -productMatrix ![0, M 0 1, M 0 2, M 0 3] := by
  have hs (i j) : M j i = -M i j := congrFun (congrFun h1 i) j
  have h0 (i) : M i i = 0 := by linarith [hs i i]
  have hm (i j) : M i 0 * M 0 j + M i 1 * M 1 j + M i 2 * M 2 j + M i 3 * M 3 j =
      (-1 : Matrix (Fin 4) (Fin 4) ℝ) i j := by
    rw [← h2, Matrix.mul_apply, Fin.sum_univ_four]
  have e00 := hm 0 0
  have e11 := hm 1 1
  have e22 := hm 2 2
  have e33 := hm 3 3
  have e12 := hm 1 2
  have e13 := hm 1 3
  have e23 := hm 2 3
  simp [h0, hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3] at e00 e11 e22 e33 e12 e13 e23
  obtain ⟨p, hp⟩ : ∃ p, p = M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2 := ⟨_, rfl⟩
  have k1 : M 2 3 = M 0 1 * p := by
    rw [hp]
    linear_combination M 2 3 * e11 - M 1 3 * e12 + M 1 2 * e13
  have k2 : M 1 3 = -(M 0 2 * p) := by
    rw [hp]
    linear_combination M 1 3 * e22 - M 2 3 * e12 - M 1 2 * e23
  have k3 : M 1 2 = M 0 3 * p := by
    rw [hp]
    linear_combination M 1 2 * e33 + M 2 3 * e13 - M 1 3 * e23
  have k4 : M 2 3 ^ 2 + M 1 3 ^ 2 + M 1 2 ^ 2 = 1 := by
    linear_combination (e00 - e11 - e22 - e33) / 2
  rw [k1, k2, k3] at k4
  rw [← hp] at h3
  have k5 : p = 1 := by
    have k6 : p ^ 2 = 1 := by linear_combination k4 + p ^ 2 * e00
    nlinarith
  rw [k5] at k1 k2 k3
  ext i j
  fin_cases i <;> fin_cases j <;> simp [productMatrix, symbolMatrix, Fin.sum_univ_four, h0, hs 0 1,
    hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3, k1, k2, k3]

variable {G R J M : Matrix (Fin 4) (Fin 4) ℝ}

/-- The matrix of the almost complex structure in an orthonormal frame. -/
private theorem orthonormal_frame (hR : R * G * Rᵀ = 1) (hJ : J * J = -1) (ho : Jᵀ * G * J = G) :
    (R * G * J * Rᵀ)ᵀ = -(R * G * J * Rᵀ) ∧ R * G * J * Rᵀ * (R * G * J * Rᵀ) = -1 ∧
      R * -Jᵀ = R * G * J * Rᵀ * R ∧ J * Rᵀ = Rᵀ * (R * G * J * Rᵀ) := by
  have h1 : Rᵀ * R * G = 1 := by
    rw [Matrix.mul_assoc]
    exact mul_eq_one_comm.1 hR
  have h2 : G * (Rᵀ * R) = 1 := mul_eq_one_comm.1 h1
  have h3 : Gᵀ = G := by
    have h4 := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one] at h4
    rw [← Matrix.mul_one Gᵀ, ← h1, ← Matrix.mul_assoc, h4, Matrix.one_mul]
  have h4 : Jᵀ * G = -(G * J) := by
    have h5 := congrArg (· * J) ho
    simp only [Matrix.mul_assoc, hJ, Matrix.mul_neg, Matrix.mul_one] at h5
    rw [← h5, neg_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, h3]
    rw [← Matrix.mul_assoc Jᵀ, ← Matrix.mul_assoc R, h4]
    simp [Matrix.mul_assoc]
  · calc _ = R * G * J * (Rᵀ * R * G) * J * Rᵀ := by simp only [Matrix.mul_assoc]
      _ = R * G * (J * J) * Rᵀ := by
        rw [h1]
        simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = -1 := by simp [hJ, hR]
  · calc _ = R * -(Jᵀ * (G * (Rᵀ * R))) := by rw [h2, Matrix.mul_one]
      _ = R * -(Jᵀ * G) * (Rᵀ * R) := by simp [Matrix.mul_assoc]
      _ = _ := by
        rw [h4, neg_neg]
        simp only [Matrix.mul_assoc]
  · calc _ = Rᵀ * R * G * (J * Rᵀ) := by rw [h1, Matrix.one_mul]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- The Pfaffian of a skew matrix in terms of complex bases. -/
private theorem sum_det_eq (hs : Mᵀ = -M) (a : Fin 4 → ℝ) :
    ∑ i, (Matrix.of ![a, M *ᵥ a, Pi.single i 1, M *ᵥ Pi.single i 1]).det =
      2 * (a ⬝ᵥ a) * (M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2) := by
  have h1 (i j) : M j i = -M i j := congrFun (congrFun hs i) j
  have h2 (i) : M i i = 0 := by linarith [h1 i i]
  have e1 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  have e2 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
  have e3 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.mulVec, dotProduct, h2, h1 0 1, h1 0 2,
    h1 0 3, h1 1 2, h1 1 3, h1 2 3, e1, e2, e3]
  ring

/-- An almost complex structure which induces the orientation is positive in an orthonormal
frame. -/
private theorem pfaffian_nonneg (hM : J * Rᵀ = Rᵀ * M) (hs : Mᵀ = -M) (hd : 0 < R.det)
    (hp : IsPositive J) : 0 ≤ M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2 := by
  have h1 (b : Fin 4 → ℝ) : J *ᵥ (Rᵀ *ᵥ b) = Rᵀ *ᵥ (M *ᵥ b) := by
    rw [Matrix.mulVec_mulVec, hM, Matrix.mulVec_mulVec]
  obtain ⟨a, ha⟩ : ∃ a, Rᵀ *ᵥ a = Pi.single 0 1 := ⟨Rᵀ⁻¹ *ᵥ Pi.single 0 1, by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (by simpa using hd.ne'), Matrix.one_mulVec]⟩
  have h2 (b : Fin 4 → ℝ) : 0 ≤ (Matrix.of ![a, M *ᵥ a, b, M *ᵥ b]).det := by
    have h3 := hp (Rᵀ *ᵥ b)
    have h4 : Matrix.of ![Pi.single 0 1, J *ᵥ Pi.single 0 1, Rᵀ *ᵥ b, J *ᵥ (Rᵀ *ᵥ b)] =
        Matrix.of ![a, M *ᵥ a, b, M *ᵥ b] * R := by
      rw [← ha, h1, h1]
      ext j ν
      rw [Matrix.mul_apply_eq_vecMul]
      fin_cases j <;> exact congrFun (Matrix.mulVec_transpose R _) ν
    rw [h4, Matrix.det_mul] at h3
    exact (mul_nonneg_iff_of_pos_right hd).1 h3
  have h3 : 0 < a ⬝ᵥ a := by
    refine (Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)).lt_of_ne' fun h => ?_
    rw [dotProduct_self_eq_zero.1 h, Matrix.mulVec_zero] at ha
    simpa using congrFun ha 0
  have h4 := (Finset.sum_nonneg fun i _ => h2 (Pi.single i 1)).trans_eq (sum_det_eq hs a)
  exact nonneg_of_mul_nonneg_right h4 (by positivity)

/-- **A positive orthogonal almost complex structure** is the product with a self-dual two-form of
length one, in an orthonormal frame. -/
theorem productMatrix_almostComplex (hR : R * G * Rᵀ = 1) (hd : 0 < R.det) (hJ : J * J = -1)
    (hp : IsPositive J) (ho : Jᵀ * G * J = G) :
    ‖WithLp.toLp 2 fun i : Fin 3 => (R * G * J * Rᵀ) 0 i.succ‖ = 1 ∧
      productMatrix (fieldForm (WithLp.toLp 2 fun i : Fin 3 => (R * G * J * Rᵀ) 0 i.succ)) =
        (R * G * J * Rᵀ)ᵀ := by
  obtain ⟨h1, h2, -, h3⟩ := orthonormal_frame hR hJ ho
  have h4 := pfaffian_nonneg h3 h1 hd hp
  set M := R * G * J * Rᵀ
  refine ⟨(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_, ?_⟩
  · have e1 (i : Fin 4) : M i 0 = -M 0 i := congrFun (congrFun h1 0) i
    have e2 := congrFun (congrFun h2 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_four, e1 1, e1 2, e1 3, self_eq_neg.1 (e1 0)] at e2
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    show M 0 1 ^ 2 + M 0 2 ^ 2 + M 0 3 ^ 2 = 1
    simp at e2
    linarith
  · rw [h1]
    refine (congrArg productMatrix (funext fun i => ?_)).trans
      (neg_eq_iff_eq_neg.2 (eq_neg_productMatrix h1 h2 h4)).symm
    fin_cases i <;> rfl

/-- The cross product of the images of two vectors under the transposed matrix. -/
private theorem sum_mul_cross (Q : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) (i : Fin 3) :
    ∑ a, Q i a * ((∑ m, Q m (a + 1) * u m) * (∑ m, Q m (a + 2) * v m) -
      (∑ m, Q m (a + 1) * v m) * ∑ m, Q m (a + 2) * u m) =
        Q.det * (u (i + 1) * v (i + 2) - v (i + 1) * u (i + 2)) := by
  fin_cases i <;> simp [Fin.sum_univ_three, Matrix.det_fin_three] <;> ring

/-- The matrix which reads the values in the orthonormal frame. -/
private def valueMatrix (R : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Fin.cons (Pi.single 0 1) fun i => Fin.cons 0 fun a => R 0 0 * R i.succ a.succ

/-- The symbol on the covector `dt` in the orthonormal frame. -/
private theorem valueMatrix_mul_symbolMatrix (hR : R * G * Rᵀ = 1) (hd : 0 < R.det)
    (h0 : ∀ a : Fin 3, R 0 a.succ = 0) :
    valueMatrix R * SingularInstanton.symbolMatrix G = (∑ k, R k 0 • symbolMatrix k) * R := by
  have h1 : G⁻¹ = Rᵀ * R := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.mul_assoc]
    exact mul_eq_one_comm.1 hR
  have h2 : √G.det = R.det⁻¹ := by
    have h3 := congrArg Matrix.det hR
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h3
    have h4 : G.det = R.det⁻¹ ^ 2 := by
      field_simp
      linarith
    rw [h4, Real.sqrt_sq (inv_nonneg.2 hd.le)]
  have h3 : R.det = R 0 0 * (R.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp [h0]
  have h4 (μ : Fin 4) (a : Fin 3) : G⁻¹ a.succ μ = ∑ m : Fin 3, R m.succ a.succ * R m.succ μ := by
    rw [h1, Matrix.mul_apply, Fin.sum_univ_succ]
    simp [h0]
  ext μ ν
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i => ?_) μ
  · have h6 : SingularInstanton.symbolMatrix G 0 ν = G⁻¹ 0 ν := rfl
    simp [valueMatrix, h6, h1, Matrix.mul_apply, symbolMatrix, Fin.sum_univ_four, Matrix.add_apply]
  rw [show valueMatrix R i.succ 0 = 0 from rfl, zero_mul, zero_add]
  refine Fin.cases ?_ (fun l => ?_) ν
  · have h6 (a : Fin 3) : SingularInstanton.symbolMatrix G a.succ 0 = 0 := rfl
    simp only [h6, mul_zero, Finset.sum_const_zero]
    fin_cases i <;> simp [symbolMatrix, Fin.sum_univ_four, Matrix.add_apply] <;> ring
  have h6 (a : Fin 3) : SingularInstanton.symbolMatrix G a.succ l.succ =
      (if a = l then 1 else 0) + √G.det * (G⁻¹ (a + 1).succ 0 * G⁻¹ (a + 2).succ l.succ -
        G⁻¹ (a + 1).succ l.succ * G⁻¹ (a + 2).succ 0) := rfl
  have h7 := sum_mul_cross (R.submatrix Fin.succ Fin.succ) (fun m => R m.succ 0)
    (fun m => R m.succ l.succ) i
  simp only [Matrix.submatrix_apply] at h7
  have h8 : R 0 0 * R.det⁻¹ * (R.submatrix Fin.succ Fin.succ).det = 1 := by
    rw [mul_right_comm, ← h3]
    exact mul_inv_cancel₀ hd.ne'
  have h9 : ∑ a : Fin 3, valueMatrix R i.succ a.succ *
      SingularInstanton.symbolMatrix G a.succ l.succ = R 0 0 * R i.succ l.succ +
        R 0 0 * R.det⁻¹ * ∑ a : Fin 3, R i.succ a.succ * (G⁻¹ (a + 1).succ 0 *
          G⁻¹ (a + 2).succ l.succ - G⁻¹ (a + 1).succ l.succ * G⁻¹ (a + 2).succ 0) := by
    simp only [h6, h2, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun a _ => ?_)
    · simp [valueMatrix]
    · simp only [valueMatrix, Fin.cons_succ]
      ring
  simp only [h4] at h9
  have h10 := h0 l
  rw [h9, h7, ← mul_assoc, h8, one_mul]
  fin_cases i <;> simp [symbolMatrix, Fin.sum_univ_four, Matrix.add_apply, h10] <;> ring

/-- The complex structure of the values in the orthonormal frame. -/
private theorem valueMatrix_mul (hR : R * G * Rᵀ = 1) (hd : 0 < R.det) (h00 : R 0 0 ≠ 0)
    (h0 : ∀ a : Fin 3, R 0 a.succ = 0) (hJ : R * -Jᵀ = M * R) {w : Fin 4 → ℝ}
    (hM : M = -productMatrix w) :
    valueMatrix R * (SingularInstanton.symbolMatrix G * -Jᵀ *
      (SingularInstanton.symbolMatrix G)⁻¹) = M * valueMatrix R := by
  set N := SingularInstanton.symbolMatrix G
  set T := ∑ k, R k 0 • symbolMatrix k
  have h1 : valueMatrix R * N = T * R := valueMatrix_mul_symbolMatrix hR hd h0
  have h2 : T * M = M * T := by
    simp only [T, hM, Matrix.mul_neg, Matrix.neg_mul, Finset.sum_mul, Finset.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, symbolMatrix_mul_productMatrix, smul_neg]
  have h3 : T * Tᵀ = (∑ k, R k 0 ^ 2) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, symbolMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.add_apply] <;> ring
  have h4 : T.det ≠ 0 := fun h => by
    have h5 := congrArg Matrix.det h3
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at h5
    have h6 : 0 < ∑ k, R k 0 ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨0, Finset.mem_univ _, by positivity⟩
    exact (pow_pos h6 _).ne h5
  have h5 : IsUnit N.det := by
    have h6 := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_mul] at h6
    exact isUnit_iff_ne_zero.2 fun h => mul_ne_zero h4 hd.ne' (h6.symm.trans (by rw [h, mul_zero]))
  calc _ = valueMatrix R * N * -Jᵀ * N⁻¹ := by simp only [Matrix.mul_assoc]
    _ = T * (R * -Jᵀ) * N⁻¹ := by rw [h1, Matrix.mul_assoc T]
    _ = M * (T * R) * N⁻¹ := by rw [hJ, ← Matrix.mul_assoc, h2, Matrix.mul_assoc M]
    _ = M * valueMatrix R := by
      rw [← h1, Matrix.mul_assoc, Matrix.mul_assoc (valueMatrix R), Matrix.mul_nonsing_inv N h5,
        Matrix.mul_one]

/-- Two matrices are applied one after the other. -/
private theorem sum_smul_sum (A B : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℍ[ℝ]) (μ : Fin 4) :
    ∑ ν, A μ ν • ∑ k, B ν k • c k = ∑ k, (A * B) μ k • c k := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

end Algebra

/-- The components of a pair to which a matrix is applied. -/
private theorem component_applyMatrix (A : Gram4) (u : PairPath) (ν : Fin 4) (t : ℝ) (x : ℍ[ℝ]) :
    component (fun t => applyMatrix (A t) (u t)) ν t x = ∑ k, A t x ν k • component u k t x := by
  rw [Fin.sum_univ_succ]
  exact Fin.cases rfl (fun _ => rfl) ν

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : InstantonKnot.MetricFrame I N 4} {F : InstantonKnot.QuaternionBundle T}
  {V : ℝ → Set ℍ[ℝ]} {G R J : Gram4} {A₀ : PairPath} {p : N → ℝ × ℍ[ℝ]} {y : N}

variable (h : IsCobordismReading V G A₀ R F p) (hy : (p y).2 ∈ V (p y).1)
  (hJ : J (p y).1 (p y).2 * J (p y).1 (p y).2 = -1) (hp : IsPositive (J (p y).1 (p y).2))
  (ho : (J (p y).1 (p y).2)ᵀ * G (p y).1 (p y).2 * J (p y).1 (p y).2 = G (p y).1 (p y).2)
include h hy hJ hp ho

/-- The matrix of the product with the two-form is that of the almost complex structure in the
orthonormal frame. -/
theorem productMatrix_structureForm : productMatrix (fieldForm (structureForm G R J p y)) =
    (R (p y).1 (p y).2 * G (p y).1 (p y).2 * J (p y).1 (p y).2 * (R (p y).1 (p y).2)ᵀ)ᵀ :=
  (productMatrix_almostComplex (h.mul_mul_transpose hy) (h.det_pos hy) hJ hp ho).2

/-- **The complex structures** of forms and of values are products with the two-form. -/
theorem structureForm_eq : ‖structureForm G R J p y‖ = 1 ∧ ∀ u : PairPath,
    readPath R p (oneFormStructure J u) y =
        -formProduct ℍ[ℝ] (fieldForm (structureForm G R J p y)) (readPath R p u y) ∧
      readValue R p (valueStructure G J u) y =
        -formProduct ℍ[ℝ] (fieldForm (structureForm G R J p y)) (readValue R p u y) := by
  have hR := h.mul_mul_transpose hy
  have hd := h.det_pos hy
  have h0 (a : Fin 3) := h.apply_zero_succ a hy
  have h00 : R (p y).1 (p y).2 0 0 ≠ 0 := fun h1 =>
    hd.ne' (Matrix.det_eq_zero_of_row_eq_zero 0 fun j => Fin.cases h1 h0 j)
  obtain ⟨h1, -, h3, -⟩ := orthonormal_frame hR hJ ho
  have h6 := neg_eq_iff_eq_neg.1 (h1.symm.trans (productMatrix_structureForm h hy hJ hp ho).symm)
  set M := R (p y).1 (p y).2 * G (p y).1 (p y).2 * J (p y).1 (p y).2 * (R (p y).1 (p y).2)ᵀ
  have h7 (a : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (μ : Fin 4) :
      (-formProduct ℍ[ℝ] (fieldForm (structureForm G R J p y)) a) μ = ∑ ν, M μ ν • a ν := by
    rw [h6, PiLp.neg_apply, InstantonKnot.formProduct_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ν _ => (neg_smul _ _).symm
  refine ⟨(productMatrix_almostComplex hR hd hJ hp ho).1,
    fun u => ⟨PiLp.ext fun μ => ?_, PiLp.ext fun μ => ?_⟩⟩
  · rw [h7]
    show ∑ ν, R (p y).1 (p y).2 μ ν •
      component (fun t => applyMatrix (fun x => -(J t x)ᵀ) (u t)) ν (p y).1 (p y).2 = _
    simp only [component_applyMatrix fun t x => -(J t x)ᵀ]
    rw [sum_smul_sum, h3, ← sum_smul_sum]
    rfl
  · have h8 (v : PairPath) (μ : Fin 4) : readValue R p v y μ =
        ∑ ν, valueMatrix (R (p y).1 (p y).2) μ ν • component v ν (p y).1 (p y).2 := by
      rw [Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i => ?_) μ
      · simp [valueMatrix, readValue, component]
      · simp [valueMatrix, readValue, component, Finset.smul_sum, mul_smul]
    rw [h7]
    simp only [h8]
    rw [sum_smul_sum, ← valueMatrix_mul hR hd h00 h0 h3 h6, ← sum_smul_sum]
    exact Finset.sum_congr rfl fun ν _ => congrArg _ (component_applyMatrix _ u ν _ _)

end FurtherProofs.Orbifold
