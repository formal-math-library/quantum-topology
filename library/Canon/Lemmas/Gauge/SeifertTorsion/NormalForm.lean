/-
Changes of bases that bring the complex of a Seifert group with three exceptional fibres to a
complex of zeros and ones.
-/
import Canon.Lemmas.Gauge.SeifertTorsion.Boundary
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The normal form of the complex

When each `Pᵢ` is a rotation of order dividing `qᵢ` with axis `aᵢ`, no non-zero vector is fixed
by `P₁` and `P₂`, and `pᵢ cᵢ - dᵢ qᵢ = ±1`, the images of the three axes in the cells `x₁, x₂`
and a section of the Fox row form a frame.  In this frame, and after exchanging these images with
the axes in the discs, the boundary matrices consist of zeros and ones; the only numbers left are
the orders `qᵢ` and the determinant of `Φ`, which is `∏ ±(3 - trace (Pᵢ ^ cᵢ))`.

* `Gauge.SeifertTorsion.frame`: the frame; `Gauge.SeifertTorsion.exchange`: the exchange.
* `Gauge.SeifertTorsion.exists_changes`: the changes of bases and their determinants.
-/

open Matrix

namespace Gauge.SeifertTorsion

/-- The frame formed by the images of the axes and a right inverse of the Fox row. -/
noncomputable def frame (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3 → Fin 3 → ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  fromCols (loops P * axisMatrix a) ((foxRow P)ᵀ * (foxRow P * (foxRow P)ᵀ)⁻¹)

/-- The exchange of the first three coordinates with the three axes in the discs. -/
def exchange (a : Fin 3 → Fin 3 → ℝ) :
    Matrix ((Fin 3 ⊕ Fin 3) ⊕ Fin 3 × Fin 3) ((Fin 3 ⊕ Fin 3) ⊕ Fin 3 × Fin 3) ℝ :=
  fromBlocks (fromBlocks 0 0 0 1) (fromRows (axisMatrix a)ᵀ 0) (fromCols (axisMatrix a) 0)
    (1 - axisMatrix a * (axisMatrix a)ᵀ)

/-- The exchange is an involution. -/
theorem exchange_mul_self {a : Fin 3 → Fin 3 → ℝ} (h : ∀ i, a i ⬝ᵥ a i = 1) :
    exchange a * exchange a = 1 := by
  have hA := transpose_axisMatrix_mul_axisMatrix h
  rw [exchange, fromBlocks_multiply, ← fromBlocks_one]
  generalize axisMatrix a = A at hA ⊢
  have hA' : Aᵀ * (A * Aᵀ) = Aᵀ := by rw [← Matrix.mul_assoc, hA, Matrix.one_mul]
  congr 1
  · rw [fromBlocks_multiply, fromRows_mul_fromCols, hA, fromBlocks_add]
    simp [fromBlocks_one]
  · rw [fromBlocks_mul_fromRows, fromRows_mul, Matrix.mul_sub, hA']
    simp
  · rw [fromCols_mul_fromBlocks, mul_fromCols, Matrix.sub_mul, Matrix.mul_assoc, hA]
    simp
  · rw [fromCols_mul_fromRows, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc A, Matrix.mul_sub,
      Matrix.mul_one, hA', sub_self]
    simp

variable {P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ} {a : Fin 3 → Fin 3 → ℝ} {q : Fin 3 → ℕ}
  (hax : ∀ i, IsAxis (P i) (a i) (q i)) (hP : P 1 * P 0 * P 2 = 1)
  (hfix : ∀ v, P 0 *ᵥ v = v → P 1 *ᵥ v = v → v = 0)

include hax hP in
/-- The Fox row kills the images of the axes. -/
theorem foxRow_mul_loopAxes : foxRow P * (loops P * axisMatrix a) = 0 := by
  rw [← Matrix.mul_assoc, foxRow_mul_loops hP, concat_mul_axisMatrix]
  ext x j
  simp [sub_mulVec, (hax j).mulVec_axis]

include hax hfix in
/-- The images of the three axes are independent. -/
theorem eq_zero_of_loopAxes_mulVec_eq_zero (g : Fin 3 → ℝ)
    (hg : (loops P * axisMatrix a) *ᵥ g = 0) : g = 0 := by
  have key : Sum.elim (g 0 • a 0 - g 2 • a 2) (g 1 • a 1 - g 2 • (P 0 *ᵥ a 2)) = 0 := by
    rw [← hg, loops, concat_mul_axisMatrix]
    funext x
    change _ = ∑ j, (_ *ᵥ a j) x * g j
    rw [Fin.sum_univ_three]
    rcases x with v | v <;>
      simp [fromRows_mulVec, neg_mulVec, (hax 2).mulVec_axis, ← mulVec_mulVec] <;> ring
  have h1 : g 0 • a 0 = g 2 • a 2 :=
    sub_eq_zero.1 (funext fun v => congrFun key (Sum.inl v))
  have h2 : g 1 • a 1 = g 2 • (P 0 *ᵥ a 2) :=
    sub_eq_zero.1 (funext fun v => congrFun key (Sum.inr v))
  have hg2 : g 2 = 0 := by
    by_contra hne
    have e0 : P 0 *ᵥ a 2 = a 2 := by
      refine smul_right_injective _ hne (?_ : g 2 • _ = g 2 • _)
      rw [← mulVec_smul, ← h1, mulVec_smul, (hax 0).mulVec_axis]
    rw [e0] at h2
    have e1 : P 1 *ᵥ a 2 = a 2 := by
      refine smul_right_injective _ hne (?_ : g 2 • _ = g 2 • _)
      rw [← mulVec_smul, ← h2, mulVec_smul, (hax 1).mulVec_axis]
    simpa [hfix _ e0 e1] using (hax 2).dotProduct_self
  have hnz : ∀ i, a i ≠ 0 := fun i h => by simpa [h] using (hax i).dotProduct_self
  rw [hg2, zero_smul] at h1 h2
  funext i
  fin_cases i
  · exact (smul_eq_zero.1 h1).resolve_right (hnz 0)
  · exact (smul_eq_zero.1 h2).resolve_right (hnz 1)
  · exact hg2

include hax hfix in
/-- The Fox row has a right inverse. -/
theorem foxRow_mul_rightInverse :
    foxRow P * ((foxRow P)ᵀ * (foxRow P * (foxRow P)ᵀ)⁻¹) = 1 := by
  rw [← Matrix.mul_assoc]
  refine Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 fun h0 => ?_)
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hT : (foxRow P)ᵀ *ᵥ v = 0 := by
    have h : ((foxRow P)ᵀ *ᵥ v) ⬝ᵥ ((foxRow P)ᵀ *ᵥ v) = 0 := by
      rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hv0, zero_dotProduct]
    simp only [dotProduct] at h
    exact funext fun x => mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_self_nonneg _).1 h x (Finset.mem_univ x))
  rw [foxRow, transpose_fromCols, fromRows_mulVec] at hT
  have hk : ∀ i, (P i - 1)ᵀ *ᵥ v = 0 → P i *ᵥ v = v := by
    intro i h
    rw [transpose_sub, transpose_one, sub_mulVec, one_mulVec, sub_eq_zero] at h
    calc P i *ᵥ v = P i *ᵥ ((P i)ᵀ *ᵥ v) := by rw [h]
      _ = v := by rw [mulVec_mulVec, mul_eq_one_comm.1 (hax i).orth, one_mulVec]
  exact hv (hfix v (hk 0 (funext fun x => congrFun hT (Sum.inl x)))
    (hk 1 (funext fun x => congrFun hT (Sum.inr x))))

include hax hP hfix in
/-- The Fox row in the frame. -/
theorem foxRow_mul_frame : foxRow P * frame P a = fromCols 0 1 := by
  rw [frame, mul_fromCols, foxRow_mul_loopAxes hax hP, foxRow_mul_rightInverse hax hfix]

include hax hP hfix in
/-- The frame is a frame. -/
theorem det_frame_ne_zero : (frame P a).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 := congrArg (foxRow P *ᵥ ·) hv0
  simp only [mulVec_mulVec, foxRow_mul_frame hax hP hfix, fromCols_mulVec, zero_mulVec,
    one_mulVec, mulVec_zero, zero_add] at h1
  rw [frame, fromCols_mulVec, h1, mulVec_zero, add_zero] at hv0
  have h2 := eq_zero_of_loopAxes_mulVec_eq_zero hax hfix _ hv0
  exact hv (funext fun x => by cases x <;> [exact congrFun h2 _; exact congrFun h1 _])

include hax hP hfix in
/-- **The normal form.** Invertible matrices `D₁, D₂, D₃` take the boundary matrices of the
complex to matrices of zeros and ones, and `det D₂ / (det D₁ det D₃)` is, up to sign, the product
of the numbers `(3 - trace (Pᵢ ^ cᵢ)) / qᵢ`. -/
theorem exists_changes (c : Fin 3 → ℕ) (p : Fin 3 → ℤ) (d : Fin 3 → ℝ)
    (hσ : ∀ i, ((p i : ℝ) * c i - d i * q i) ^ 2 = 1) (hne : ∀ i, P i ^ c i ≠ 1) :
    ∃ (D₁ : Matrix ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) ℝ)
      (D₂ : Matrix ((Fin 3 ⊕ Fin 3) ⊕ Fin 3 × Fin 3) ((Fin 3 ⊕ Fin 3) ⊕ Fin 3 × Fin 3) ℝ)
      (D₃ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ),
      D₁.det ≠ 0 ∧ D₂.det ≠ 0 ∧ D₃.det ≠ 0 ∧
      fromCols (fromCols 0 1) 0 = boundaryOne P * D₁ ∧
      D₁ * fromBlocks (fromBlocks 1 0 0 0) 0 (fromCols 0 1) 0 = boundaryTwo P q p * D₂ ∧
      D₂ * fromRows 0 1 = boundaryThree P q c p d * D₃ ∧
      |D₂.det / (D₁.det * D₃.det)| = ∏ i, (3 - (P i ^ c i).trace) / q i := by
  have hq : ∀ i, P i ^ q i = 1 := fun i => (hax i).pow_eq_one
  have hEW := foxRow_mul_rightInverse hax hfix
  have hΩ := det_frame_ne_zero hax hP hfix
  have hEΩ := foxRow_mul_frame hax hP hfix
  have hAA := transpose_axisMatrix_mul_axisMatrix fun i => (hax i).dotProduct_self
  have hN : powerSums P q =
      axisMatrix a * diagonal (fun i => (q i : ℝ)) * (axisMatrix a)ᵀ := by
    rw [axisMatrix_mul_diagonal_mul_transpose, powerSums]
    exact congrArg blockDiagonal (funext fun i => (hax i).sum_pow)
  set W := (foxRow P)ᵀ * (foxRow P * (foxRow P)ᵀ)⁻¹ with hW
  set A := axisMatrix a with hA
  set S := blockDiagonal fun i => P i ^ c i - 1 with hS
  set u := fun i => (p i : ℝ) • ∑ l ∈ Finset.range (c i), P i ^ l -
    d i • ∑ l ∈ Finset.range (q i), P i ^ l with hu
  set σ : Fin 3 → ℝ := fun i => (p i : ℝ) * c i - d i * q i with hσdef
  have hσσ : ∀ i, σ i * σ i = 1 := by
    intro i
    rw [← sq]
    exact hσ i
  set Sh := -(W * concat fun i => (p i : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) with hSh
  set T := -(loops P * blockDiagonal u) - Sh * S with hT
  have hSA : S * A = 0 := by
    rw [hS, hA, blockDiagonal_mul_axisMatrix (t := 0) fun i => by
      rw [sub_mulVec, (hax i).pow_mulVec_axis, one_mulVec, sub_self, Pi.zero_apply, zero_smul]]
    simp
  have hAS : Aᵀ * S = 0 := transpose_axisMatrix_mul_blockDiagonal fun i => by
    rw [vecMul_sub, (hax i).vecMul_pow_axis, vecMul_one, sub_self]
  have huA : blockDiagonal u * A = A * diagonal σ := blockDiagonal_mul_axisMatrix fun i => by
    simp [hu, hσdef, sub_mulVec, smul_mulVec, sum_mulVec, (hax i).pow_mulVec_axis, sub_smul,
      smul_smul, ← Nat.cast_smul_eq_nsmul ℝ]
  have hET : foxRow P * T = 0 := by
    rw [hT, hSh, Matrix.mul_sub, Matrix.mul_neg, foxRow_mul_loops_mul_blockDiagonal hP,
      ← Matrix.mul_assoc, Matrix.mul_neg, ← Matrix.mul_assoc, hEW, Matrix.one_mul,
      Matrix.neg_mul, sub_neg_eq_add, hS, concat_mul_blockDiagonal]
    ext x ⟨v, i⟩
    simp [hu, concat, Matrix.mul_sub, mul_geom_sum, hq]
  set K := ((frame P a)⁻¹ * T).toRows₁ with hK
  have hUK : loops P * A * K = T := by
    have h1 : frame P a * ((frame P a)⁻¹ * T) = T := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hΩ), Matrix.one_mul]
    have h2 : ((frame P a)⁻¹ * T).toRows₂ = 0 := by
      have h3 := congrArg (foxRow P * ·) h1
      simp only [← Matrix.mul_assoc, hEΩ, hET] at h3
      rw [Matrix.mul_assoc, ← fromRows_toRows ((frame P a)⁻¹ * T), fromCols_mul_fromRows] at h3
      simpa using h3
    rw [← fromRows_toRows ((frame P a)⁻¹ * T), ← hK, h2, frame, ← hA, ← hW, fromCols_mul_fromRows,
      Matrix.mul_zero, add_zero] at h1
    exact h1
  have hKA : K * A = -diagonal σ := by
    have h1 : loops P * A * (K * A + diagonal σ) = 0 := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc _ K, hUK, hT, Matrix.sub_mul, Matrix.neg_mul,
        Matrix.mul_assoc, huA, Matrix.mul_assoc Sh, hSA, Matrix.mul_zero, sub_zero,
        ← Matrix.mul_assoc, neg_add_cancel]
    refine eq_neg_of_add_eq_zero_left (Matrix.ext fun i j => ?_)
    exact congrFun (eq_zero_of_loopAxes_mulVec_eq_zero hax hfix (fun i => (K * A + diagonal σ) i j)
      (funext fun x => congrFun (congrFun h1 x) j)) i
  set Φ := S + A * K with hΦ
  set L := K + diagonal σ * Aᵀ with hL
  have hLA : L * A = 0 := by
    rw [hL, Matrix.add_mul, hKA, Matrix.mul_assoc, hAA, Matrix.mul_one, neg_add_cancel]
  set Φ₀ := blockDiagonal fun i => P i ^ c i - 1 + (-σ i) • vecMulVec (a i) (a i) with hΦ₀
  have hΦ₀' : Φ₀ = S - A * diagonal σ * Aᵀ := by
    rw [axisMatrix_mul_diagonal_mul_transpose, hΦ₀, hS, ← blockDiagonal_sub]
    congr 1
    funext i
    simp [sub_eq_add_neg]
  have hfac : Φ = Φ₀ * (1 + A * (-(diagonal σ * L))) := by
    have h1 : Φ₀ * A = -(A * diagonal σ) := by
      rw [hΦ₀', Matrix.sub_mul, hSA, Matrix.mul_assoc, hAA, Matrix.mul_one, zero_sub]
    have h2 : diagonal σ * diagonal σ = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext hσσ)
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, Matrix.mul_assoc A, ← Matrix.mul_assoc (diagonal σ), h2, Matrix.one_mul, hΦ₀', hΦ,
      hL, Matrix.mul_add, ← Matrix.mul_assoc A]
    abel
  have hdetΦ : Φ.det = ∏ i, -σ i * (3 - (P i ^ c i).trace) := by
    rw [hfac, det_mul, det_one_add_mul_comm, Matrix.neg_mul, Matrix.mul_assoc, hLA,
      Matrix.mul_zero, neg_zero, add_zero, det_one, mul_one, hΦ₀, det_blockDiagonal]
    exact Finset.prod_congr rfl fun i _ => (hax i).det_pow_sub_one_add (c i) _
  have hpos : ∀ i, 0 < 3 - (P i ^ c i).trace := fun i =>
    sub_pos.2 ((hax i).trace_pow_lt_three (hne i))
  have hΦ0 : Φ.det ≠ 0 := by
    rw [hdetΦ]
    refine Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero ?_ (hpos i).ne'
    intro h
    have := hσσ i
    simp [neg_eq_zero.1 h] at this
  set g : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim (fun i => (q i : ℝ)) 1 with hg
  have hRdet : |(exchange a).det| = 1 := by
    have h1 := congrArg det (exchange_mul_self fun i => (hax i).dotProduct_self)
    rw [det_mul, det_one, ← abs_mul_abs_self] at h1
    exact (mul_self_eq_one_iff.1 h1).resolve_right fun h => by
      linarith [abs_nonneg (exchange a).det]
  have hR0 : (exchange a).det ≠ 0 := fun h => by simp [h] at hRdet
  refine ⟨fromBlocks (frame P a * diagonal g) 0 0 1, fromBlocks (frame P a) Sh 0 1 * exchange a,
    Φ⁻¹, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det_fromBlocks_zero₂₁, det_one, mul_one, det_mul, det_diagonal]
    refine mul_ne_zero hΩ (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    cases i <;> simp [hg, (hax _).ne_zero]
  · rw [det_mul, det_fromBlocks_zero₂₁, det_one, mul_one]
    exact mul_ne_zero hΩ hR0
  · rw [det_nonsing_inv]
    simpa using hΦ0
  · rw [boundaryOne, fromCols_mul_fromBlocks, ← Matrix.mul_assoc, hEΩ]
    ext x ((y | y) | y) <;> simp [mul_diagonal, hg]
  · have h1 : boundaryTwo P q p * fromBlocks (frame P a) Sh 0 1 =
        fromBlocks 0 (loops P * powerSums P q) (fromCols 0 1) 0 := by
      rw [boundaryTwo, fromBlocks_multiply, hEΩ, hSh, Matrix.mul_neg, Matrix.mul_neg,
        ← Matrix.mul_assoc (foxRow P), hEW]
      simp
    have h2 : frame P a * diagonal g =
        fromCols (loops P * A * diagonal fun i => (q i : ℝ)) W := by
      ext x (y | y) <;> simp [frame, ← hA, ← hW, mul_diagonal, hg]
    rw [← Matrix.mul_assoc, h1, h2, exchange, fromBlocks_multiply, fromBlocks_multiply, ← hA, hN]
    simp [fromCols_mul_fromBlocks, mul_fromCols, Matrix.mul_sub, Matrix.mul_assoc, hAA,
      fromCols_mul_fromRows]
    rw [← Matrix.mul_assoc Aᵀ, hAA, Matrix.one_mul, sub_self]
  · have h1 : fromBlocks (frame P a) Sh 0 1 * (exchange a * fromRows 0 Φ) =
        boundaryThree P q c p d := by
      rw [exchange, fromBlocks_mul_fromRows, ← hA]
      have e1 : Aᵀ * Φ = K := by
        rw [hΦ, Matrix.mul_add, hAS, ← Matrix.mul_assoc, hAA, Matrix.one_mul, zero_add]
      have e2 : (1 - A * Aᵀ) * Φ = S := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, e1, hΦ, add_sub_cancel_right]
      rw [Matrix.mul_zero, zero_add, Matrix.mul_zero, zero_add, fromRows_mul, e1, e2,
        Matrix.zero_mul, fromBlocks_mul_fromRows, frame, fromCols_mul_fromRows, ← hA, hUK,
        Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, Matrix.one_mul, hT, sub_add_cancel,
        boundaryThree]
    rw [← h1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, fromRows_mul, Matrix.zero_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hΦ0)]
  · simp only [det_mul, det_fromBlocks_zero₂₁, det_one, mul_one, det_diagonal, det_nonsing_inv,
      Ring.inverse_eq_inv', Fintype.prod_sum_type]
    have hσabs : ∀ i, |σ i| = 1 := fun i => by
      rcases mul_self_eq_one_iff.1 (hσσ i) with h | h <;> simp [h]
    simp [hg, abs_div, abs_mul, hRdet, hdetΦ, Finset.abs_prod, hσabs,
      fun i => abs_of_pos (hpos i), Finset.prod_div_distrib]
    field_simp

end Gauge.SeifertTorsion
