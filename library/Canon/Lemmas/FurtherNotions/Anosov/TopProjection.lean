/-
The first left singular vectors of an invertible matrix.
-/
import Canon.FockGoncharov.HigherTeichmuller.Anosov
import Canon.Lemmas.GarsideBaxter.Anosov.SingularValueCompound
import Canon.Lemmas.FurtherNotions.Anosov.SingularValues
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The projection to the first singular vectors

The orthogonal projection to the span of the first left singular vectors of an invertible matrix
moves by little when the matrix is multiplied on the right and the gap between the singular values
is large.

## Main definitions

* `FurtherNotions.Anosov.topProj A p`: the projection to the first `p` left singular vectors of `A`.
* `FurtherNotions.Anosov.ratio A p`: the quotient of two consecutive singular values.

## Main results

* `FurtherNotions.Anosov.exists_svd`: the singular value decomposition.
* `FurtherNotions.Anosov.norm_topProj_sub_topProj_le`
-/

open Matrix Module FockGoncharov
open scoped Matrix.Norms.L2Operator MatrixGroups

namespace FurtherNotions.Anosov

variable {m : ℕ}

/-- A matrix stretches lengths by at most its norm. -/
theorem norm_toEuclideanLin_le (A : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ‖toEuclideanLin A x‖ ≤ ‖A‖ * ‖x‖ :=
  (toEuclideanCLM (n := Fin m) (𝕜 := ℝ) A).le_opNorm x

theorem toEuclideanLin_mul_apply (A B : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    toEuclideanLin (A * B) x = toEuclideanLin A (toEuclideanLin B x) := by
  simp [toLpLin_apply, mulVec_mulVec]

theorem toEuclideanLin_one_apply (x : EuclideanSpace ℝ (Fin m)) :
    toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ) x = x := by
  simp

/-- The image of a subspace under an invertible matrix has the same dimension. -/
theorem finrank_map_toEuclideanLin (B : GL (Fin m) ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin m))) :
    finrank ℝ (W.map (toEuclideanLin B.val)) = finrank ℝ W := by
  refine (Submodule.equivMapOfInjective _ (fun x y h => ?_) W).finrank_eq.symm
  rw [← toEuclideanLin_one_apply x, ← toEuclideanLin_one_apply y, ← Units.inv_mul B,
    toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, h]

/-- Multiplication by `B` on the right multiplies the singular values by at most its norm. -/
theorem singularValue_mul_le (A : Matrix (Fin m) (Fin m) ℝ) (B : GL (Fin m) ℝ) (k : ℕ) :
    singularValue (A * B.val) k ≤ singularValue A k * ‖B.val‖ := by
  obtain ⟨W, hW, h⟩ := exists_submodule_norm_le (toEuclideanLin A) k
  refine singularValues_le _ (W := W.map (toEuclideanLin B⁻¹.val))
    (by rwa [finrank_map_toEuclideanLin])
    (mul_nonneg ((toEuclideanLin A).singularValues_nonneg k) (norm_nonneg _)) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hy' : toEuclideanLin B.val
      (toEuclideanLin B⁻¹.val y) = y := by
    rw [← toEuclideanLin_mul_apply, Units.mul_inv, toEuclideanLin_one_apply]
  rw [toEuclideanLin_mul_apply, hy', mul_assoc]
  refine (h y hy).trans (mul_le_mul_of_nonneg_left ?_ ((toEuclideanLin A).singularValues_nonneg k))
  conv_lhs => rw [← hy']
  exact norm_toEuclideanLin_le _ _

/-- Multiplication by `B` on the left multiplies the singular values by at most its norm. -/
theorem singularValue_mul_le' (A B : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    singularValue (B * A) k ≤ ‖B‖ * singularValue A k := by
  obtain ⟨W, hW, h⟩ := exists_submodule_norm_le (toEuclideanLin A) k
  refine singularValues_le _ hW
    (mul_nonneg (norm_nonneg _) ((toEuclideanLin A).singularValues_nonneg k)) fun x hx => ?_
  rw [toEuclideanLin_mul_apply, mul_assoc]
  exact (norm_toEuclideanLin_le _ _).trans (mul_le_mul_of_nonneg_left (h x hx) (norm_nonneg _))

/-- The singular values of an invertible matrix are positive. -/
theorem singularValue_pos (A : GL (Fin m) ℝ) {k : ℕ} (hk : k < m) :
    0 < singularValue A.val k := by
  refine (LinearMap.injective_iff_forall_lt_finrank_singularValues_pos _).1 (fun x y h => ?_) _
    (by simpa using hk)
  rw [← toEuclideanLin_one_apply x, ← toEuclideanLin_one_apply y, ← Units.inv_mul A,
    toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, h]

/-- The singular values of the inverse are at most the inverse singular values in opposite order. -/
theorem singularValue_inv_le (A : GL (Fin m) ℝ) {k l : ℕ} (h : k + l + 1 = m) :
    singularValue A⁻¹.val k ≤
      (singularValue A.val l)⁻¹ := by
  have hl : 0 < singularValue A.val l := singularValue_pos A (by omega)
  obtain ⟨W, hW, hW'⟩ := exists_submodule_le_norm
    (toEuclideanLin A.val) (k := l) (by simp; omega)
  refine singularValues_le _ (W := W.map (toEuclideanLin A.val))
    (by rw [finrank_map_toEuclideanLin, finrank_euclideanSpace_fin]; omega)
    (inv_nonneg.2 hl.le) ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [← toEuclideanLin_mul_apply, Units.inv_mul, toEuclideanLin_one_apply, inv_mul_eq_div,
    le_div_iff₀ hl, mul_comm]
  exact hW' y hy

/-- The singular values of the inverse are at least the inverse singular values in opposite
order. -/
theorem inv_singularValue_le (A : GL (Fin m) ℝ) {k l : ℕ} (h : k + l + 1 = m) :
    (singularValue A.val l)⁻¹ ≤ singularValue A⁻¹.val k := by
  have hl : 0 < singularValue A.val l := singularValue_pos A (by omega)
  obtain ⟨W, hW, hW'⟩ := exists_submodule_norm_le (toEuclideanLin A.val) l
  rw [finrank_euclideanSpace_fin] at hW
  refine le_singularValues _ (W := W.map (toEuclideanLin A.val))
    (by rw [finrank_map_toEuclideanLin]; omega) ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [← toEuclideanLin_mul_apply, Units.inv_mul, toEuclideanLin_one_apply, inv_mul_eq_div,
    div_le_iff₀ hl, mul_comm]
  exact hW' y hy

/-- **Singular value decomposition** of an invertible matrix. -/
theorem exists_svd (A : GL (Fin m) ℝ) : ∃ U V : unitary (Matrix (Fin m) (Fin m) ℝ),
    A.val = U * diagonal (fun i : Fin m =>
      singularValue A.val i) * star (V : Matrix (Fin m) (Fin m) ℝ) := by
  obtain ⟨V, hV, hAV⟩ := GarsideBaxter.Anosov.exists_orthogonal_transpose_mul_eq_diagonal
    A.val
  set σ : Fin m → ℝ := fun i => singularValue A.val i
  have hσ : ∀ i, σ i ≠ 0 := fun i => (singularValue_pos A i.2).ne'
  set U := A.val * V * diagonal fun i => (σ i)⁻¹
  have hU : Uᵀ * U = 1 := by
    have : Uᵀ * U = diagonal (fun i => (σ i)⁻¹) * ((A.val * V)ᵀ *
        (A.val * V)) * diagonal fun i => (σ i)⁻¹ := by
      simp only [U, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    rw [this, hAV, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    show (σ i)⁻¹ * σ i ^ 2 * (σ i)⁻¹ = 1
    field_simp [hσ i]
  have hs : ∀ M : Matrix (Fin m) (Fin m) ℝ, star M = Mᵀ := fun M => by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨⟨U, Unitary.mem_iff.2 ⟨by rw [hs, hU], by rw [hs, mul_eq_one_comm.1 hU]⟩⟩,
    ⟨V, Unitary.mem_iff.2 ⟨by rw [hs, hV], by rw [hs, mul_eq_one_comm.1 hV]⟩⟩, ?_⟩
  show _ = U * _ * star V
  rw [hs, Matrix.mul_assoc _ (diagonal _) (diagonal _), diagonal_mul_diagonal]
  have : (diagonal fun i => (σ i)⁻¹ * σ i) = (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [← diagonal_one]
    congr 1
    ext i
    exact inv_mul_cancel₀ (hσ i)
  rw [this, Matrix.mul_one, Matrix.mul_assoc, mul_eq_one_comm.1 hV, Matrix.mul_one]

theorem norm_unitary_mul_mul_star (U V : unitary (Matrix (Fin m) (Fin m) ℝ))
    (M : Matrix (Fin m) (Fin m) ℝ) :
    ‖(U : Matrix (Fin m) (Fin m) ℝ) * M * star (V : Matrix (Fin m) (Fin m) ℝ)‖ = ‖M‖ := by
  rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

/-- The left factor of some singular value decomposition of `A`. -/
noncomputable def leftFrame (A : GL (Fin m) ℝ) : unitary (Matrix (Fin m) (Fin m) ℝ) :=
  (exists_svd A).choose

/-- The right factor of the same singular value decomposition of `A`. -/
noncomputable def rightFrame (A : GL (Fin m) ℝ) : unitary (Matrix (Fin m) (Fin m) ℝ) :=
  (exists_svd A).choose_spec.choose

theorem leftFrame_mul_mul_star (A : GL (Fin m) ℝ) :
    (leftFrame A).val * diagonal (fun i : Fin m => singularValue A.val i) *
      star (rightFrame A).val = A.val :=
  (exists_svd A).choose_spec.choose_spec.symm

/-- The projection to the first `p` coordinates. -/
def coordProj (m p : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  diagonal fun i => if (i : ℕ) < p then 1 else 0

/-- The orthogonal projection to the span of the first `p` left singular vectors of `A`, taken from
some singular value decomposition. -/
noncomputable def topProj (A : GL (Fin m) ℝ) (p : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  (leftFrame A).val * coordProj m p * star (leftFrame A).val

theorem star_topProj (A : GL (Fin m) ℝ) (p : ℕ) : star (topProj A p) = topProj A p := by
  have h : star (coordProj m p) = coordProj m p := by
    rw [coordProj, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
  rw [topProj, star_mul, star_mul, star_star, mul_assoc, h]

theorem topProj_mul_topProj (A : GL (Fin m) ℝ) {p q : ℕ} (h : p ≤ q) :
    topProj A q * topProj A p = topProj A p := by
  have e : ∀ (U : unitary (Matrix (Fin m) (Fin m) ℝ)) (D D' : Matrix (Fin m) (Fin m) ℝ),
      U.val * D * star U.val * (U.val * D' * star U.val) = U.val * (D * D') * star U.val :=
    fun U D D' => by
      simp only [mul_assoc]
      rw [← mul_assoc (star U.val) U.val, Unitary.coe_star_mul_self, one_mul]
  rw [topProj, topProj, e, coordProj, coordProj, diagonal_mul_diagonal]
  congr 3
  ext i
  split_ifs <;> first | omega | simp

theorem trace_topProj (A : GL (Fin m) ℝ) {p : ℕ} (hp : p ≤ m) : (topProj A p).trace = p := by
  rw [topProj, trace_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul, coordProj,
    trace_diagonal, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one, Fin.card_filter_val_lt, min_eq_right hp]

/-- The part of `A` off its first `p` left singular vectors has norm at most the next singular
value. -/
theorem norm_one_sub_topProj_mul_le (A : GL (Fin m) ℝ) (p : ℕ) :
    ‖(1 - topProj A p) * A.val‖ ≤ singularValue A.val p := by
  have hV := leftFrame_mul_mul_star A
  set V := rightFrame A
  have e : ∀ (U : unitary (Matrix (Fin m) (Fin m) ℝ)) (D S : Matrix (Fin m) (Fin m) ℝ),
      (1 - U.val * D * star U.val) * (U.val * S * star V.val) =
        U.val * ((1 - D) * S) * star V.val := fun U D S => by
      rw [sub_mul, one_mul, mul_assoc _ (star U.val), ← mul_assoc (star U.val),
        ← mul_assoc (star U.val), Unitary.coe_star_mul_self, one_mul]
      noncomm_ring
  have e' : (1 - topProj A p) * A.val = (leftFrame A).val * diagonal (fun i : Fin m =>
      if (i : ℕ) < p then 0 else singularValue A.val i) * star V.val := by
    have h := e (leftFrame A) (coordProj m p) (diagonal fun i => singularValue A.val i)
    rw [hV] at h
    refine h.trans ?_
    congr 2
    rw [coordProj, ← diagonal_one, diagonal_sub, diagonal_mul_diagonal]
    congr 1
    ext i
    split_ifs <;> simp
  rw [e', norm_unitary_mul_mul_star, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg ((toEuclideanLin A.val).singularValues_nonneg p)).2 fun i => ?_
  split_ifs with h
  · simpa using (toEuclideanLin A.val).singularValues_nonneg p
  · exact (Real.norm_of_nonneg ((toEuclideanLin A.val).singularValues_nonneg i)).trans_le
      ((toEuclideanLin A.val).singularValues_antitone (not_lt.1 h))

/-- The inverse of `A` stretches its first left singular vectors by at most the inverse of the last
of their singular values. -/
theorem norm_inv_mul_topProj_le (A : GL (Fin m) ℝ) {p : ℕ} (hp : p < m) :
    ‖A⁻¹.val * topProj A (p + 1)‖ ≤ (singularValue A.val p)⁻¹ := by
  have hV := leftFrame_mul_mul_star A
  set V := rightFrame A
  have hσ : ∀ i : Fin m, singularValue A.val i ≠ 0 := fun i => (singularValue_pos A i.2).ne'
  have e : ∀ (U : unitary (Matrix (Fin m) (Fin m) ℝ)) (D S : Matrix (Fin m) (Fin m) ℝ),
      U.val * S * star V.val * (V.val * D * star U.val) = U.val * (S * D) * star U.val :=
    fun U D S => by
      simp only [mul_assoc]
      rw [← mul_assoc (star V.val) V.val, Unitary.coe_star_mul_self, one_mul]
  have e' : A⁻¹.val * topProj A (p + 1) = V.val * diagonal (fun i : Fin m =>
      if (i : ℕ) < p + 1 then (singularValue A.val i)⁻¹ else 0) * star (leftFrame A).val := by
    rw [Units.inv_mul_eq_iff_eq_mul]
    have h := e (leftFrame A) (diagonal fun i : Fin m =>
      if (i : ℕ) < p + 1 then (singularValue A.val i)⁻¹ else 0)
      (diagonal fun i => singularValue A.val i)
    rw [hV] at h
    rw [h, topProj, coordProj, diagonal_mul_diagonal]
    congr 3
    ext i
    split_ifs <;> simp [hσ i]
  rw [e', norm_unitary_mul_mul_star, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (inv_nonneg.2 (singularValue_pos A hp).le)).2 fun i => ?_
  split_ifs with h
  · rw [Real.norm_of_nonneg (inv_nonneg.2 (singularValue_pos A i.2).le)]
    exact inv_anti₀ (singularValue_pos A hp)
      ((toEuclideanLin A.val).singularValues_antitone (Nat.lt_succ_iff.1 h))
  · simpa using (singularValue_pos A hp).le

/-- The quotient of two consecutive singular values. -/
noncomputable def ratio (A : GL (Fin m) ℝ) (p : ℕ) : ℝ :=
  singularValue A.val (p + 1) / singularValue A.val p

theorem ratio_nonneg (A : GL (Fin m) ℝ) (p : ℕ) : 0 ≤ ratio A p :=
  div_nonneg ((toEuclideanLin A.val).singularValues_nonneg _)
    ((toEuclideanLin A.val).singularValues_nonneg _)

/-- The matrix `g` carries the first left singular vectors of `A` close to those of `g * A * B`. -/
theorem norm_one_sub_topProj_mul_mul_topProj_le (g A B : GL (Fin m) ℝ) {p : ℕ} (hp : p < m) :
    ‖(1 - topProj (g * A * B) (p + 1)) * (g.val * topProj A (p + 1))‖ ≤
      ‖g.val‖ * (‖B.val‖ * ‖B⁻¹.val‖) * ratio A p := by
  set P := 1 - topProj (g * A * B) (p + 1)
  have e : P * (g.val * topProj A (p + 1)) =
      P * (g * A * B).val * (B⁻¹.val * (A⁻¹.val * topProj A (p + 1))) := by
    rw [mul_assoc P, ← mul_assoc (g * A * B).val, ← mul_assoc ((g * A * B).val * _),
      ← Units.val_mul, ← Units.val_mul, show g * A * B * B⁻¹ * A⁻¹ = g by group]
  have h1 : singularValue (g * A * B).val (p + 1) ≤
      ‖g.val‖ * singularValue A.val (p + 1) * ‖B.val‖ := by
    rw [Units.val_mul, Units.val_mul]
    exact (singularValue_mul_le _ _ _).trans
      (mul_le_mul_of_nonneg_right (singularValue_mul_le' _ _ _) (norm_nonneg _))
  have h0 := (toEuclideanLin A.val).singularValues_nonneg (p + 1)
  rw [e]
  calc _ ≤ ‖P * (g * A * B).val‖ * (‖B⁻¹.val‖ * ‖A⁻¹.val * topProj A (p + 1)‖) :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ‖g.val‖ * singularValue A.val (p + 1) * ‖B.val‖ *
        (‖B⁻¹.val‖ * (singularValue A.val p)⁻¹) :=
        mul_le_mul ((norm_one_sub_topProj_mul_le _ _).trans h1) (mul_le_mul_of_nonneg_left
          (norm_inv_mul_topProj_le A hp) (norm_nonneg _)) (by positivity)
          (mul_nonneg (mul_nonneg (norm_nonneg _) h0) (norm_nonneg _))
    _ = _ := by rw [ratio]; ring

/-- Two orthogonal projections are close when each is small off the image of the other. -/
theorem norm_sub_le_of_star_eq {P Q : Matrix (Fin m) (Fin m) ℝ} (hP : star P = P)
    (hQ : star Q = Q) : ‖P - Q‖ ≤ ‖(1 - P) * Q‖ + ‖(1 - Q) * P‖ := by
  have h : P - Q = star ((1 - Q) * P) - (1 - P) * Q := by
    rw [star_mul, star_sub, star_one, hP, hQ]
    noncomm_ring
  rw [h, add_comm]
  exact (norm_sub_le _ _).trans_eq (by rw [norm_star])

/-- Multiplication on the right moves the first left singular vectors by little. -/
theorem norm_topProj_sub_topProj_le (A B : GL (Fin m) ℝ) {p : ℕ} (hp : p < m) :
    ‖topProj (A * B) (p + 1) - topProj A (p + 1)‖ ≤
      ‖B.val‖ * ‖B⁻¹.val‖ * (ratio A p + ratio (A * B) p) := by
  by_cases hm : m = 0
  · omega
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have h1 := norm_one_sub_topProj_mul_mul_topProj_le 1 A B hp
  have h2 := norm_one_sub_topProj_mul_mul_topProj_le 1 (A * B) B⁻¹ hp
  simp only [one_mul, Units.val_one, norm_one, mul_inv_cancel_right, inv_inv] at h1 h2
  refine (norm_sub_le_of_star_eq (star_topProj _ _) (star_topProj _ _)).trans ?_
  linarith

end FurtherNotions.Anosov
