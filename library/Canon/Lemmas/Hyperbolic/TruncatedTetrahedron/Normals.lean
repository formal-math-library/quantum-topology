/-
The Gram matrix of the faces of a truncated tetrahedron.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Cofactor
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Minkowski

/-!
# Normals and vertices of a truncated tetrahedron

The vertices, scaled to pair to one with the unit normals of the opposite faces, are the dual
basis of the unit normals.  So their pairings are the negated inverse of the Gram matrix of the
dihedral angles, and the three angles at each vertex have sum below `π`.

## Main results

* `UpperHalfSpace.TruncatedTetrahedron.sum_pairing_smul_of_dual`: the expansion in a dual basis.
* `UpperHalfSpace.TruncatedTetrahedron.gramDual`: the dual basis of four vectors with the Gram
  matrix of given angles.
* `UpperHalfSpace.TruncatedTetrahedron.minkowskiPairing_unitNormal`: the Gram matrix.
* `UpperHalfSpace.TruncatedTetrahedron.isHyperidealAngles_angles`.
* `UpperHalfSpace.TruncatedTetrahedron.axis`: a future timelike vector pairing positively with
  the causal vectors of the cone of the tetrahedron.
-/

noncomputable section

open Real Matrix

namespace UpperHalfSpace.TruncatedTetrahedron

/-- The matrix of the form `x₀y₀ - x₁y₁ - x₂y₂ - x₃y₃`. -/
def signatureMatrix : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, -1, -1, -1]

/-- The Minkowski pairing as a matrix product. -/
theorem minkowskiPairing_eq_dotProduct (x y : Fin 4 → ℝ) :
    minkowskiPairing x y = x ⬝ᵥ signatureMatrix *ᵥ y := by
  simp [minkowskiPairing, signatureMatrix, dotProduct, mulVec_diagonal, Fin.sum_univ_four]
  ring

/-- The entries of a product with the signature are pairings of rows. -/
theorem mul_signature_mul_transpose_apply (A B : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (A * (signatureMatrix * Bᵀ)) i j = minkowskiPairing (A i) (B j) := by
  rw [minkowskiPairing_eq_dotProduct, mul_apply]
  simp only [dotProduct, mulVec, mul_apply, transpose_apply]

section Dual

variable {v n : Fin 4 → Fin 4 → ℝ}
  (hd : ∀ t i, minkowskiPairing (v t) (n i) = if t = i then 1 else 0)
include hd

/-- Dual bases give inverse matrices. -/
theorem of_mul_signature_mul_of_dual :
    (Matrix.of v) * (signatureMatrix * (Matrix.of n)ᵀ) = 1 := by
  ext t i
  rw [mul_signature_mul_transpose_apply, one_apply]
  exact hd t i

/-- The expansion of a vector in a dual basis. -/
theorem sum_pairing_smul_of_dual (y : Fin 4 → ℝ) :
    ∑ s, minkowskiPairing y (n s) • v s = y := by
  have h := congrArg transpose (mul_eq_one_comm.1 (of_mul_signature_mul_of_dual hd))
  rw [transpose_mul, transpose_mul, transpose_transpose, transpose_one] at h
  have hη : signatureMatrixᵀ = signatureMatrix := diagonal_transpose _
  rw [hη] at h
  have h' := congrArg (· *ᵥ y) h
  rw [one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at h'
  conv_rhs => rw [← h']
  funext j
  rw [mulVec, dotProduct, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, transpose_apply, minkowskiPairing_comm,
    minkowskiPairing_eq_dotProduct]
  exact mul_comm _ _

/-- A vector pairing to zero with all of a basis vanishes. -/
theorem eq_zero_of_dual {y : Fin 4 → ℝ} (hy : ∀ s, minkowskiPairing y (n s) = 0) : y = 0 := by
  rw [← sum_pairing_smul_of_dual hd y]
  simp [hy]

/-- The pairing of two vectors in terms of a dual basis. -/
theorem minkowskiPairing_eq_sum_of_dual (y z : Fin 4 → ℝ) :
    minkowskiPairing y z = ∑ s, minkowskiPairing y (n s) * minkowskiPairing (v s) z := by
  conv_lhs => rw [← sum_pairing_smul_of_dual hd y]
  simp only [minkowskiPairing_sum_left, minkowskiPairing_smul_left]

end Dual

/-- The dual basis of four vectors `n` with the pairings `-gramMatrix α`. -/
def gramDual (α : Fin 6 → ℝ) (n : Fin 4 → Fin 4 → ℝ) (t : Fin 4) : Fin 4 → ℝ :=
  -(gramMatrix α).det⁻¹ • ∑ j, (gramMatrix α).adjugate t j • n j

section GramDual

variable {α : Fin 6 → ℝ} {n : Fin 4 → Fin 4 → ℝ} (hdet : (gramMatrix α).det ≠ 0)
  (hn : ∀ i j, minkowskiPairing (n i) (n j) = -gramMatrix α i j)
include hdet hn

/-- The dual vectors pair to one with their normal and to zero with the others. -/
theorem gramDual_pairing (t i : Fin 4) :
    minkowskiPairing (gramDual α n t) (n i) = if t = i then 1 else 0 := by
  have h := congrFun (congrFun (adjugate_mul (gramMatrix α)) t) i
  rw [mul_apply, Matrix.smul_apply, one_apply, smul_eq_mul] at h
  simp only [gramDual, minkowskiPairing_smul_left, minkowskiPairing_sum_left, hn, mul_neg,
    Finset.sum_neg_distrib, h]
  split_ifs <;> field_simp

/-- The dual vectors pair by the negated inverse of the Gram matrix. -/
theorem gramDual_pairing_gramDual (t u : Fin 4) :
    minkowskiPairing (gramDual α n t) (gramDual α n u) =
      -(gramMatrix α).adjugate t u / (gramMatrix α).det := by
  nth_rw 1 [gramDual]
  simp only [minkowskiPairing_smul_left, minkowskiPairing_sum_left,
    minkowskiPairing_comm (n _) (gramDual α n u), gramDual_pairing hdet hn]
  simp
  ring

end GramDual

variable (T : TruncatedTetrahedron)

/-- The inward unit normal of the face `i`. -/
def unitNormal (i : Fin 4) : Fin 4 → ℝ :=
  (√(-minkowskiPairing (T.normal i) (T.normal i)))⁻¹ • T.normal i

/-- The vertex `t`, scaled to pair to one with the unit normal of the opposite face. -/
def dualVertex (t : Fin 4) : Fin 4 → ℝ :=
  (minkowskiPairing (T.vertex t) (T.unitNormal t))⁻¹ • T.vertex t

/-- The normals have negative squares. -/
theorem sqrt_neg_normal_pos (i : Fin 4) : 0 < √(-minkowskiPairing (T.normal i) (T.normal i)) :=
  Real.sqrt_pos.2 (neg_pos.2 (T.normal_spacelike i))

/-- A vertex pairs positively with the opposite unit normal. -/
theorem vertex_unitNormal_pos (t : Fin 4) :
    0 < minkowskiPairing (T.vertex t) (T.unitNormal t) := by
  rw [unitNormal, minkowskiPairing_smul_right]
  exact mul_pos (inv_pos.2 (T.sqrt_neg_normal_pos t)) (T.vertex_pairing_pos t)

/-- The scaled vertices are dual to the unit normals. -/
theorem minkowskiPairing_dualVertex_unitNormal (t i : Fin 4) :
    minkowskiPairing (T.dualVertex t) (T.unitNormal i) = if t = i then 1 else 0 := by
  rw [dualVertex, minkowskiPairing_smul_left]
  split_ifs with h
  · subst h; exact inv_mul_cancel₀ (T.vertex_unitNormal_pos t).ne'
  · simp [unitNormal, minkowskiPairing_smul_right, T.vertex_orthogonal i t (Ne.symm h)]

/-- The scaled vertices have negative squares. -/
theorem minkowskiPairing_dualVertex_self_neg (t : Fin 4) :
    minkowskiPairing (T.dualVertex t) (T.dualVertex t) < 0 := by
  rw [dualVertex, minkowskiPairing_smul_left, minkowskiPairing_smul_right, ← mul_assoc]
  exact mul_neg_of_pos_of_neg
    (mul_self_pos.2 (inv_ne_zero (T.vertex_unitNormal_pos t).ne')) (T.vertex_hyperideal t)

/-- The dual expansion of a vector. -/
theorem sum_pairing_smul_dualVertex (y : Fin 4 → ℝ) :
    ∑ s, minkowskiPairing y (T.unitNormal s) • T.dualVertex s = y :=
  sum_pairing_smul_of_dual T.minkowskiPairing_dualVertex_unitNormal y

/-- The pairings of two expansions. -/
theorem minkowskiPairing_eq_sum (y z : Fin 4 → ℝ) :
    minkowskiPairing y z = ∑ s, minkowskiPairing y (T.unitNormal s) *
      minkowskiPairing (T.dualVertex s) z :=
  minkowskiPairing_eq_sum_of_dual T.minkowskiPairing_dualVertex_unitNormal y z

/-- Minus the pairings of the unit normals. -/
def normalGram : Matrix (Fin 4) (Fin 4) ℝ :=
  .of fun i j => -minkowskiPairing (T.unitNormal i) (T.unitNormal j)

/-- The pairings of the dual vertices. -/
def vertexGram : Matrix (Fin 4) (Fin 4) ℝ :=
  .of fun t s => minkowskiPairing (T.dualVertex t) (T.dualVertex s)

/-- The Gram matrices of normals and of vertices are negatively inverse. -/
theorem normalGram_mul_vertexGram : T.normalGram * T.vertexGram = -1 := by
  ext i t
  have h := T.minkowskiPairing_eq_sum (T.unitNormal i) (T.dualVertex t)
  rw [minkowskiPairing_comm, T.minkowskiPairing_dualVertex_unitNormal] at h
  rw [mul_apply, Matrix.neg_apply, one_apply]
  simp only [normalGram, vertexGram, of_apply, neg_mul, Finset.sum_neg_distrib, neg_inj]
  rw [← h]
  simp only [eq_comm]

/-- The Gram matrix of the normals has negative determinant. -/
theorem det_normalGram_neg : T.normalGram.det < 0 := by
  set N : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of T.unitNormal with hNdef
  have hN : T.normalGram = -(N * (signatureMatrix * Nᵀ)) := by
    ext i j
    rw [Matrix.neg_apply, mul_signature_mul_transpose_apply]
    rfl
  have h1 := congrArg det
    (of_mul_signature_mul_of_dual T.minkowskiPairing_dualVertex_unitNormal)
  rw [← hNdef] at h1
  rw [det_mul, det_mul, det_transpose, det_one] at h1
  have hne : N.det ≠ 0 := fun h0 => by simp [h0] at h1
  have hη : signatureMatrix.det = -1 := by simp [signatureMatrix, Fin.prod_univ_four]
  rw [hN, det_neg, det_mul, det_mul, det_transpose, hη]
  simp only [Fintype.card_fin]
  have := mul_self_pos.2 hne
  linarith

/-- The cofactors are the pairings of the scaled vertices times minus the determinant. -/
theorem adjugate_normalGram (t s : Fin 4) :
    T.normalGram.adjugate t s =
      -T.normalGram.det * minkowskiPairing (T.dualVertex t) (T.dualVertex s) := by
  have h := congrArg (T.normalGram.adjugate * ·) T.normalGram_mul_vertexGram
  simp only [← Matrix.mul_assoc, adjugate_mul, smul_mul, Matrix.one_mul, Matrix.mul_neg,
    Matrix.mul_one] at h
  have h' := congrFun (congrFun h t) s
  simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, vertexGram, of_apply] at h'
  linarith

/-- The unit normals have Gram entry one. -/
theorem normalGram_self (i : Fin 4) : T.normalGram i i = 1 := by
  have h := T.sqrt_neg_normal_pos i
  have h2 := Real.mul_self_sqrt (neg_nonneg.2 (T.normal_spacelike i).le)
  simp only [normalGram, of_apply, unitNormal, minkowskiPairing_smul_left,
    minkowskiPairing_smul_right]
  field_simp
  linarith

/-- Two dual vertices pair to at least the geometric mean of the negated squares. -/
theorem dualVertex_pairing_bounds {k l : Fin 4} (hkl : k ≠ l) :
    0 < minkowskiPairing (T.dualVertex k) (T.dualVertex l) ∧
      minkowskiPairing (T.dualVertex k) (T.dualVertex k) *
        minkowskiPairing (T.dualVertex l) (T.dualVertex l) ≤
          minkowskiPairing (T.dualVertex k) (T.dualVertex l) ^ 2 := by
  obtain ⟨e, rfl, rfl⟩ := exists_perm_apply_two_three hkl
  obtain ⟨w, hw0, hww, h0, h1, hpos⟩ := T.faces_meet (e 0) (e 1) (e.injective.ne (by decide))
  have hx : ∀ i, 0 ≤ minkowskiPairing w (T.unitNormal i) := fun i => by
    rw [unitNormal, minkowskiPairing_smul_right]
    exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (hpos i)
  have hz : minkowskiPairing w (T.unitNormal (e 0)) = 0 ∧
      minkowskiPairing w (T.unitNormal (e 1)) = 0 := by
    simp [unitNormal, minkowskiPairing_smul_right, h0, h1]
  set x := minkowskiPairing w (T.unitNormal (e 2)) with hxdef
  set y := minkowskiPairing w (T.unitNormal (e 3)) with hydef
  have hw : w = x • T.dualVertex (e 2) + y • T.dualVertex (e 3) := by
    conv_lhs => rw [← T.sum_pairing_smul_dualVertex w]
    rw [← Equiv.sum_comp e, Fin.sum_univ_four, hz.1, hz.2, zero_smul, zero_smul, zero_add, zero_add]
  set A := minkowskiPairing (T.dualVertex (e 2)) (T.dualVertex (e 2)) with hA
  set B := minkowskiPairing (T.dualVertex (e 3)) (T.dualVertex (e 3)) with hB
  set C := minkowskiPairing (T.dualVertex (e 2)) (T.dualVertex (e 3)) with hC
  have hq : 0 ≤ A * x ^ 2 + 2 * C * x * y + B * y ^ 2 := by
    refine hww.trans_eq ?_
    rw [hA, hB, hC]
    conv_lhs => rw [hw]
    simp only [minkowskiPairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hA0 := T.minkowskiPairing_dualVertex_self_neg (e 2)
  have hB0 := T.minkowskiPairing_dualVertex_self_neg (e 3)
  rw [← hA] at hA0; rw [← hB] at hB0
  have hx0 : 0 ≤ x := hx _
  have hy0 : 0 ≤ y := hx _
  have hxp : 0 < x := by
    refine hx0.lt_of_ne fun hx' => ?_
    rw [← hx'] at hq hw
    rcases hy0.lt_or_eq with hy | hy
    · have := mul_neg_of_neg_of_pos hB0 (pow_pos hy 2); nlinarith
    · exact hw0 (by rw [hw, ← hy]; simp)
  have hyp : 0 < y := by
    refine hy0.lt_of_ne fun hy' => ?_
    rw [← hy'] at hq
    have := mul_neg_of_neg_of_pos hA0 (pow_pos hxp 2); nlinarith
  have hCpos : 0 < C := by
    by_contra hC'
    have h2 := mul_neg_of_neg_of_pos hA0 (pow_pos hxp 2)
    have h3 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hC') (mul_nonneg hx0 hy0)
    nlinarith
  refine ⟨hCpos, ?_⟩
  have h4 : A * (A * x ^ 2 + 2 * C * x * y + B * y ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hA0.le hq
  by_contra h5
  have h6 := mul_pos (sub_pos.2 (not_le.1 h5)) (pow_pos hyp 2)
  nlinarith [sq_nonneg (A * x + C * y)]

/-- The entries off the diagonal are at most one in absolute value. -/
theorem abs_normalGram_le_one {i j : Fin 4} (hij : i ≠ j) : |T.normalGram i j| ≤ 1 := by
  obtain ⟨k, hk⟩ : ∃ k, i ≠ k ∧ j ≠ k := by
    clear hij
    revert i j
    decide
  obtain ⟨e, rfl, rfl, -⟩ := exists_perm_apply_zero_one_two hij hk.1 hk.2
  obtain ⟨-, -, h, -⟩ := adjugate_fin_four_unit
    (M := T.normalGram.submatrix e e)
    (Matrix.IsSymm.ext fun a b => by simp [normalGram, minkowskiPairing_comm (T.unitNormal (e b))])
    (fun a => T.normalGram_self (e a))
  rw [det_submatrix_equiv_self, adjugate_submatrix_equiv_self] at h
  simp only [submatrix_apply, T.adjugate_normalGram] at h
  have h2 := (T.dualVertex_pairing_bounds
    (k := e 2) (l := e 3) (e.injective.ne (by decide))).2
  have hd := T.det_normalGram_neg
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg T.normalGram.det)
  rw [abs_le]
  have h4 : 0 ≤ 1 - T.normalGram (e 0) (e 1) ^ 2 := by
    by_contra h5
    have := mul_neg_of_pos_of_neg (neg_pos.2 hd) (not_le.1 h5)
    linarith
  constructor <;> nlinarith

/-- **The Gram matrix of the faces is that of the dihedral angles.** -/
theorem gramMatrix_angles : gramMatrix T.angles = T.normalGram := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · rw [T.normalGram_self]; simp [gramMatrix]
  have key : ∀ i j, i ≠ j → cos (T.dihedralAngle i j) = -T.normalGram i j := fun i j h => by
    have hb := abs_le.1 (T.abs_normalGram_le_one h)
    have heq : minkowskiPairing (T.normal i) (T.normal j) /
        √(minkowskiPairing (T.normal i) (T.normal i) * minkowskiPairing (T.normal j) (T.normal j)) =
          -T.normalGram i j := by
      rw [← neg_mul_neg (minkowskiPairing (T.normal i) (T.normal i)),
        Real.sqrt_mul (neg_nonneg.2 (T.normal_spacelike i).le)]
      simp only [normalGram, of_apply, neg_neg, unitNormal, minkowskiPairing_smul_left,
        minkowskiPairing_smul_right]
      field_simp
    rw [dihedralAngle, heq, Real.cos_arccos (by linarith) (by linarith)]
  rw [gramMatrix, of_apply, if_neg hij]
  rcases lt_or_gt_of_ne hij with h | h
  · rw [angles_edgeIndex T h, key i j hij, neg_neg]
  · rw [edgeIndex_comm, angles_edgeIndex T h, key j i hij.symm, neg_neg]
    simp [normalGram, minkowskiPairing_comm (T.unitNormal i)]

/-- The pairings of the unit normals. -/
theorem minkowskiPairing_unitNormal (i j : Fin 4) :
    minkowskiPairing (T.unitNormal i) (T.unitNormal j) = -gramMatrix T.angles i j := by
  simp [gramMatrix_angles, normalGram]

/-- The pairings of the dual vertices. -/
theorem minkowskiPairing_dualVertex (t s : Fin 4) :
    minkowskiPairing (T.dualVertex t) (T.dualVertex s) =
      (gramMatrix T.angles).adjugate t s / -(gramMatrix T.angles).det := by
  rw [gramMatrix_angles, T.adjugate_normalGram,
    mul_div_cancel_left₀ _ (neg_ne_zero.2 T.det_normalGram_neg.ne)]

/-- **The three dihedral angles at a vertex have sum below `π`.** -/
theorem isHyperidealAngles_angles : IsHyperidealAngles T.angles := by
  refine isHyperidealAngles_of_adjugate (fun k => ?_) ?_ (fun t => ?_) (fun p q hpq => ?_)
  · fin_cases k <;>
      simp [angles, dihedralAngle, Real.arccos_nonneg, Real.arccos_le_pi]
  · rw [gramMatrix_angles]; exact T.det_normalGram_neg
  · rw [gramMatrix_angles, T.adjugate_normalGram]
    exact mul_neg_of_pos_of_neg (neg_pos.2 T.det_normalGram_neg)
      (T.minkowskiPairing_dualVertex_self_neg t)
  · rw [gramMatrix_angles, T.adjugate_normalGram]
    exact mul_pos (neg_pos.2 T.det_normalGram_neg) (T.dualVertex_pairing_bounds hpq).1

/-- The dual vertices are the dual basis of the unit normals for the angles of `T`. -/
theorem dualVertex_eq_gramDual (t : Fin 4) :
    T.dualVertex t = gramDual T.angles T.unitNormal t := by
  have hdet : (gramMatrix T.angles).det ≠ 0 := by
    rw [gramMatrix_angles]; exact T.det_normalGram_neg.ne
  rw [← T.sum_pairing_smul_dualVertex (gramDual T.angles T.unitNormal t)]
  simp [gramDual_pairing hdet T.minkowskiPairing_unitNormal]

/-- The truncated tetrahedron in terms of the unit normals and their dual basis. -/
theorem toSet_eq : T.toSet = {p | ∀ i, 0 ≤ minkowskiPairing (toMinkowski p) (T.unitNormal i) ∧
    0 ≤ minkowskiPairing (toMinkowski p) (T.dualVertex i)} := by
  ext p
  simp only [toSet, Set.mem_ofPred_eq, unitNormal, dualVertex, minkowskiPairing_smul_right,
    mul_nonneg_iff_of_pos_left (inv_pos.2 (T.sqrt_neg_normal_pos _))]
  refine forall_congr' fun i => and_congr_right fun _ => ?_
  exact (mul_nonneg_iff_of_pos_left (inv_pos.2
    (mul_pos (inv_pos.2 (T.sqrt_neg_normal_pos i)) (T.vertex_pairing_pos i)))).symm

/-- A timelike vector pairs positively with a future timelike one iff it is future. -/
theorem minkowskiPairing_pos_iff {x y : Fin 4 → ℝ} (hx : 0 < minkowskiPairing x x)
    (hy : 0 < minkowskiPairing y y) (hx0 : 0 < x 0) :
    0 < minkowskiPairing x y ↔ 0 < y 0 := by
  refine ⟨fun h => ?_, minkowskiPairing_pos hx.le hx0 hy⟩
  rcases lt_trichotomy (y 0) 0 with h0 | h0 | h0
  · have hn := minkowskiPairing_pos hx.le hx0 (y := -y)
      (by simp only [minkowskiPairing, Pi.neg_apply] at hy ⊢; linarith) (by simpa using h0)
    simp only [minkowskiPairing, Pi.neg_apply] at h hn
    linarith
  · simp only [minkowskiPairing, h0] at hy
    nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  · exact h0

/-- A timelike vector in the middle of the cone of the tetrahedron. -/
def axis : Fin 4 → ℝ :=
  ∑ t, (√(-minkowskiPairing (T.dualVertex t) (T.dualVertex t)))⁻¹ • T.dualVertex t

/-- The axis pairs positively with every scaled vertex. -/
theorem axis_dualVertex_pos (s : Fin 4) : 0 < minkowskiPairing T.axis (T.dualVertex s) := by
  set r := fun t => √(-minkowskiPairing (T.dualVertex t) (T.dualVertex t)) with hr
  have hr0 : ∀ t, 0 < r t := fun t =>
    Real.sqrt_pos.2 (neg_pos.2 (T.minkowskiPairing_dualVertex_self_neg t))
  have hself : ∀ t, minkowskiPairing (T.dualVertex t) (T.dualVertex t) = -r t ^ 2 := fun t => by
    rw [hr, Real.sq_sqrt (neg_nonneg.2 (T.minkowskiPairing_dualVertex_self_neg t).le), neg_neg]
  have hoff : ∀ t, t ≠ s → r s ≤ (r t)⁻¹ * minkowskiPairing (T.dualVertex t) (T.dualVertex s) :=
    fun t ht => by
      obtain ⟨h1, h2⟩ := T.dualVertex_pairing_bounds ht
      rw [hself, hself, neg_mul_neg, ← mul_pow] at h2
      rw [le_inv_mul_iff₀ (hr0 t)]
      exact le_of_pow_le_pow_left₀ two_ne_zero h1.le h2
  simp only [axis, minkowskiPairing_sum_left, minkowskiPairing_smul_left]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s)]
  have hs : (r s)⁻¹ * minkowskiPairing (T.dualVertex s) (T.dualVertex s) = -r s := by
    rw [hself]; have := hr0 s; field_simp
  rw [hs]
  have h := Finset.card_nsmul_le_sum (Finset.univ.erase s) _ (r s)
    fun t ht => hoff t (Finset.ne_of_mem_erase ht)
  rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  push_cast at h
  linarith [hr0 s]

/-- The axis has positive square. -/
theorem axis_self_pos : 0 < minkowskiPairing T.axis T.axis := by
  nth_rw 2 [axis]
  simp only [minkowskiPairing_sum_right, minkowskiPairing_smul_right]
  exact Finset.sum_pos (fun t _ => mul_pos (inv_pos.2 (Real.sqrt_pos.2
    (neg_pos.2 (T.minkowskiPairing_dualVertex_self_neg t)))) (T.axis_dualVertex_pos t))
    Finset.univ_nonempty

/-- The axis points to the future. -/
theorem axis_zero_pos : 0 < T.axis 0 := by
  obtain ⟨p, hp⟩ := T.nonempty
  refine (minkowskiPairing_pos_iff ((toMinkowski_self p).symm ▸ one_pos)
    T.axis_self_pos (toMinkowski_zero_pos p)).1 ?_
  have hp' : ∀ i, 0 ≤ minkowskiPairing (toMinkowski p) (T.unitNormal i) := fun i => by
    rw [unitNormal, minkowskiPairing_smul_right]
    exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (hp i)
  have hne : ∃ i, 0 < minkowskiPairing (toMinkowski p) (T.unitNormal i) := by
    by_contra! h
    have h0 := T.sum_pairing_smul_dualVertex (toMinkowski p)
    simp only [fun i => le_antisymm (h i) (hp' i), zero_smul, Finset.sum_const_zero] at h0
    have := toMinkowski_zero_pos p
    rw [← h0] at this
    exact lt_irrefl _ this
  rw [T.minkowskiPairing_eq_sum (toMinkowski p) T.axis]
  obtain ⟨i, hi⟩ := hne
  exact Finset.sum_pos' (fun t _ => mul_nonneg (hp' t)
      (minkowskiPairing_comm (T.dualVertex t) T.axis ▸ (T.axis_dualVertex_pos t).le))
    ⟨i, Finset.mem_univ i,
      mul_pos hi (minkowskiPairing_comm (T.dualVertex i) T.axis ▸ T.axis_dualVertex_pos i)⟩

end UpperHalfSpace.TruncatedTetrahedron
