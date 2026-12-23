/-
Pairs of independent vectors of space and rotations.
-/
import Canon.HigherFusion.Ribbon.Picture
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Instances.Matrix

/-!
# Pairs of rows and rotations

Two independent vectors of space are completed by their cross product to a matrix of positive
determinant.  The Gram–Schmidt process carries them, through pairs that span the same plane, to
the first two rows of a rotation, and fixes such rows.

## Main definitions

* `HigherFusion.RowPair`: pairs with non-zero cross product.
* `HigherFusion.crossMatrix`: their completion.
* `HigherFusion.straightPairs`: the path from the orthonormal pair to the pair.
* `HigherFusion.gramRotation`: the rotation of a pair.
-/

open scoped Matrix unitInterval

noncomputable section

namespace HigherFusion

/-- Pairs of vectors of space with non-zero cross product. -/
abbrev RowPair : Type :=
  {v : Fin 2 → Fin 3 → ℝ // v 0 ⨯₃ v 1 ≠ 0}

/-- A non-zero vector has positive square. -/
theorem dotProduct_self_pos {v : Fin 3 → ℝ} (h : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
    (Ne.symm (mt dotProduct_self_eq_zero.1 h))

/-- A square is not negative. -/
theorem dotProduct_self_nonneg (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- A pair completed by its cross product. -/
def crossMatrix (v : RowPair) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![v.1 0, v.1 1, v.1 0 ⨯₃ v.1 1]

/-- The first two rows of the completion. -/
theorem crossMatrix_castSucc (v : RowPair) (i : Fin 2) : crossMatrix v i.castSucc = v.1 i := by
  fin_cases i <;> rfl

/-- The completion has positive determinant. -/
theorem det_crossMatrix_pos (v : RowPair) : 0 < (crossMatrix v).det := by
  change 0 < Matrix.det ![v.1 0, v.1 1, v.1 0 ⨯₃ v.1 1]
  rw [← triple_product_eq_det, triple_product_permutation, triple_product_permutation]
  exact dotProduct_self_pos v.2

/-- The determinant is the product of the third row with the cross product of the others. -/
theorem det_eq_dotProduct_cross (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.det = A 2 ⬝ᵥ (A 0 ⨯₃ A 1) := by
  rw [← triple_product_permutation, ← triple_product_permutation, triple_product_eq_det]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The first two rows of an invertible matrix. -/
def topRows (A : Matrix (Fin 3) (Fin 3) ℝ) (h : A.det ≠ 0) : RowPair :=
  ⟨fun i => A i.castSucc, fun h0 => h (by
    rw [det_eq_dotProduct_cross, show A 0 ⨯₃ A 1 = 0 from h0, dotProduct_zero])⟩

/-- The rows of a completion are the pair. -/
theorem topRows_crossMatrix (v : RowPair) :
    topRows (crossMatrix v) (det_crossMatrix_pos v).ne' = v :=
  Subtype.ext (funext (crossMatrix_castSucc v))

/-- Completions depend continuously on the pair. -/
theorem continuous_crossMatrix : Continuous crossMatrix := by
  have h : ∀ (i : Fin 2) (j : Fin 3), Continuous fun v : RowPair => v.1 i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [crossMatrix, cross_apply] <;>
    first
      | exact h _ _
      | exact ((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))

/-- The matrix of a rotation has determinant one and is orthogonal. -/
theorem rotationMatrix_facts (r : Matrix.rotationGroup 3) :
    (rotationMatrix r).det = 1 ∧ rotationMatrix r * (rotationMatrix r)ᵀ = 1 :=
  ⟨r.2, (Matrix.mem_orthogonalGroup_iff _ _).1 r.1.2⟩

/-- A rotation is completed from its first two rows. -/
theorem crossMatrix_topRows_rotationMatrix (r : Matrix.rotationGroup 3)
    (h : (rotationMatrix r).det ≠ 0) :
    crossMatrix (topRows (rotationMatrix r) h) = rotationMatrix r := by
  obtain ⟨hd, ho⟩ := rotationMatrix_facts r
  set A := rotationMatrix r
  have hadj : A.adjugate = Aᵀ := by
    calc A.adjugate = A.adjugate * (A * Aᵀ) := by rw [ho, mul_one]
      _ = Aᵀ := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, hd, one_smul, one_mul]
  have key : A 2 = A 0 ⨯₃ A 1 := by
    funext j
    have := congrFun (congrFun hadj j) 2
    rw [Matrix.transpose_apply] at this
    rw [← this, Matrix.adjugate_fin_three]
    fin_cases j <;> simp [cross_apply, mul_comm, neg_add_eq_sub]
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact key.symm

/-- The pair with positive multiples of the vectors and the second moved along the first. -/
def triPair (p q r : ℝ) (hp : 0 < p) (hr : 0 < r) (v : RowPair) : RowPair :=
  ⟨![p • v.1 0, r • v.1 1 + q • v.1 0], by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_smul,
      LinearMap.smul_apply, map_add, cross_self, smul_zero, add_zero, smul_smul]
    exact smul_ne_zero (mul_pos hr hp).ne' v.2⟩

/-- Moving a pair so keeps the vectors orthogonal to both. -/
theorem triPair_dotProduct_eq_zero_iff {p q r : ℝ} (hp : 0 < p) (hr : 0 < r) (v : RowPair)
    (x : Fin 3 → ℝ) :
    (∀ i, (triPair p q r hp hr v).1 i ⬝ᵥ x = 0) ↔ ∀ i, v.1 i ⬝ᵥ x = 0 := by
  simp only [triPair, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_dotProduct, add_dotProduct, smul_eq_mul, mul_eq_zero, hp.ne', false_or]
  refine and_congr_right fun h0 => ?_
  rw [h0, mul_zero, add_zero, mul_eq_zero, or_iff_right hr.ne']

/-- The length of the first vector. -/
def firstLength (v : RowPair) : ℝ :=
  √(v.1 0 ⬝ᵥ v.1 0)

/-- The length of the cross product. -/
def crossLength (v : RowPair) : ℝ :=
  √((v.1 0 ⨯₃ v.1 1) ⬝ᵥ (v.1 0 ⨯₃ v.1 1))

/-- The first vector is not zero. -/
theorem firstLength_pos (v : RowPair) : 0 < firstLength v :=
  Real.sqrt_pos.2 (dotProduct_self_pos fun h => v.2 (by rw [h, map_zero, LinearMap.zero_apply]))

/-- The cross product is not zero. -/
theorem crossLength_pos (v : RowPair) : 0 < crossLength v :=
  Real.sqrt_pos.2 (dotProduct_self_pos v.2)

/-- The positivity of the coefficients along the path. -/
theorem combination_pos {c : ℝ} (hc : 0 < c) (u : I) : 0 < (1 - (u : ℝ)) * c + u := by
  rcases u.2.2.lt_or_eq with h | h
  · nlinarith [u.2.1]
  · rw [h]
    norm_num

/-- **The path from the orthonormal pair to the pair**, spanning the same plane. -/
def straightPairs (u : I) (v : RowPair) : RowPair :=
  triPair ((1 - (u : ℝ)) * (firstLength v)⁻¹ + u)
    ((1 - (u : ℝ)) * (-(v.1 0 ⬝ᵥ v.1 1) / (firstLength v * crossLength v)))
    ((1 - (u : ℝ)) * (firstLength v / crossLength v) + u)
    (combination_pos (inv_pos.2 (firstLength_pos v)) u)
    (combination_pos (div_pos (firstLength_pos v) (crossLength_pos v)) u) v

/-- The path ends at the pair. -/
theorem straightPairs_one (v : RowPair) : straightPairs 1 v = v := by
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i <;> simp [straightPairs, triPair]

/-- The path depends continuously on time and pair. -/
theorem continuous_straightPairs : Continuous fun w : I × RowPair => straightPairs w.1 w.2 := by
  have h : ∀ i : Fin 2, Continuous fun w : I × RowPair => w.2.1 i := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have hu : Continuous fun w : I × RowPair => (w.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hd : ∀ i j : Fin 2, Continuous fun w : I × RowPair => w.2.1 i ⬝ᵥ w.2.1 j := fun i j =>
    (h i).dotProduct (h j)
  have hc : Continuous fun w : I × RowPair => w.2.1 0 ⨯₃ w.2.1 1 := by
    have e : ∀ i j, Continuous fun w : I × RowPair => w.2.1 i j := fun i j =>
      (continuous_apply j).comp (h i)
    refine continuous_pi fun j => ?_
    fin_cases j <;> simp [cross_apply] <;>
      exact ((e _ _).mul (e _ _)).sub ((e _ _).mul (e _ _))
  have hf : Continuous fun w : I × RowPair => firstLength w.2 := (hd 0 0).sqrt
  have hl : Continuous fun w : I × RowPair => crossLength w.2 := (hc.dotProduct hc).sqrt
  have hf' := hf.inv₀ fun w => (firstLength_pos w.2).ne'
  have hr := hf.div hl fun w => (crossLength_pos w.2).ne'
  have hq := (hd 0 1).neg.div (hf.mul hl) fun w =>
    (mul_pos (firstLength_pos w.2) (crossLength_pos w.2)).ne'
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  · exact (((continuous_const.sub hu).mul hf').add hu).smul (h 0)
  · exact ((((continuous_const.sub hu).mul hr).add hu).smul (h 1)).add
      (((continuous_const.sub hu).mul hq).smul (h 0))

/-- The orthonormal pair. -/
theorem orthonormal_straightPairs_zero (v : RowPair) :
    (straightPairs 0 v).1 0 ⬝ᵥ (straightPairs 0 v).1 0 = 1 ∧
      (straightPairs 0 v).1 1 ⬝ᵥ (straightPairs 0 v).1 1 = 1 ∧
      (straightPairs 0 v).1 0 ⬝ᵥ (straightPairs 0 v).1 1 = 0 := by
  have hf := (firstLength_pos v).ne'
  have hl := (crossLength_pos v).ne'
  have h1 : firstLength v ^ 2 = v.1 0 ⬝ᵥ v.1 0 :=
    Real.sq_sqrt (dotProduct_self_nonneg (v.1 0))
  have h2 : crossLength v ^ 2 =
      v.1 0 ⬝ᵥ v.1 0 * (v.1 1 ⬝ᵥ v.1 1) - v.1 0 ⬝ᵥ v.1 1 * (v.1 0 ⬝ᵥ v.1 1) := by
    refine (Real.sq_sqrt (dotProduct_self_nonneg (v.1 0 ⨯₃ v.1 1))).trans ?_
    rw [cross_dot_cross, dotProduct_comm (v.1 1) (v.1 0)]
  simp only [straightPairs, triPair, Set.Icc.coe_zero, sub_zero, one_mul, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct_smul, smul_dotProduct,
    add_dotProduct, dotProduct_add, smul_eq_mul, dotProduct_comm (v.1 1) (v.1 0)]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · linear_combination -h1
  · linear_combination (firstLength v ^ 2 * (v.1 1 ⬝ᵥ v.1 1) - (v.1 0 ⬝ᵥ v.1 1) * (v.1 0 ⬝ᵥ v.1 1))
      * h1 - firstLength v ^ 2 * h2
  · linear_combination (v.1 0 ⬝ᵥ v.1 1) * h1

/-- An orthonormal pair completes to a rotation. -/
theorem crossMatrix_mem_rotationGroup {w : RowPair} (h₀ : w.1 0 ⬝ᵥ w.1 0 = 1)
    (h₁ : w.1 1 ⬝ᵥ w.1 1 = 1) (h₀₁ : w.1 0 ⬝ᵥ w.1 1 = 0) :
    crossMatrix w * (crossMatrix w)ᵀ = 1 ∧ (crossMatrix w).det = 1 := by
  have h₁₀ : w.1 1 ⬝ᵥ w.1 0 = 0 := (dotProduct_comm _ _).trans h₀₁
  have hc : (w.1 0 ⨯₃ w.1 1) ⬝ᵥ (w.1 0 ⨯₃ w.1 1) = 1 := by
    rw [cross_dot_cross, h₀, h₁, h₀₁, zero_mul, sub_zero, one_mul]
  refine ⟨?_, (det_eq_dotProduct_cross _).trans hc⟩
  ext i j
  rw [Matrix.mul_apply', show (fun k => (crossMatrix w)ᵀ k j) = crossMatrix w j from rfl]
  fin_cases i <;> fin_cases j <;>
    simp [show ∀ a, crossMatrix w a = ![w.1 0, w.1 1, w.1 0 ⨯₃ w.1 1] a from fun _ => rfl, h₀, h₁,
        h₀₁, h₁₀, hc, dot_self_cross, dot_cross_self,
      dotProduct_comm (w.1 0 ⨯₃ w.1 1)]

/-- **The rotation of a pair.** -/
def gramRotation : C(RowPair, Matrix.rotationGroup 3) where
  toFun v := ⟨⟨crossMatrix (straightPairs 0 v), (Matrix.mem_orthogonalGroup_iff _ _).2
      (crossMatrix_mem_rotationGroup (orthonormal_straightPairs_zero v).1
        (orthonormal_straightPairs_zero v).2.1 (orthonormal_straightPairs_zero v).2.2).1⟩,
    (crossMatrix_mem_rotationGroup (orthonormal_straightPairs_zero v).1
        (orthonormal_straightPairs_zero v).2.1 (orthonormal_straightPairs_zero v).2.2).2⟩
  continuous_toFun := ((continuous_crossMatrix.comp (continuous_straightPairs.comp
    (continuous_const.prodMk continuous_id))).subtype_mk _).subtype_mk _

/-- The rows of the rotation of a pair. -/
theorem topRows_gramRotation (v : RowPair) (h : (rotationMatrix (gramRotation v)).det ≠ 0) :
    topRows (rotationMatrix (gramRotation v)) h = straightPairs 0 v :=
  topRows_crossMatrix _

/-- Rows of rotations are orthonormal and so fixed by straightening. -/
theorem straightPairs_topRows_rotationMatrix (u : I) (r : Matrix.rotationGroup 3)
    (h : (rotationMatrix r).det ≠ 0) :
    straightPairs u (topRows (rotationMatrix r) h) = topRows (rotationMatrix r) h := by
  obtain ⟨hd, ho⟩ := rotationMatrix_facts r
  have e : ∀ i j, rotationMatrix r i ⬝ᵥ rotationMatrix r j =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by
    rw [← congrFun (congrFun ho i) j, Matrix.mul_apply']
    rfl
  set v := topRows (rotationMatrix r) h
  have h₀ : v.1 0 ⬝ᵥ v.1 0 = 1 := (e 0 0).trans rfl
  have h₁ : v.1 1 ⬝ᵥ v.1 1 = 1 := (e 1 1).trans rfl
  have h₀₁ : v.1 0 ⬝ᵥ v.1 1 = 0 := (e 0 1).trans (Matrix.one_apply_ne (by decide))
  have hc : crossLength v = 1 := by
    rw [crossLength, cross_dot_cross, h₀, h₁, h₀₁, zero_mul, sub_zero, one_mul, Real.sqrt_one]
  have hf : firstLength v = 1 := by rw [firstLength, h₀, Real.sqrt_one]
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i <;> simp [straightPairs, triPair, hc, hf, h₀₁]

/-- The rotation of the rows of a rotation is the rotation. -/
theorem gramRotation_topRows (r : Matrix.rotationGroup 3) (h : (rotationMatrix r).det ≠ 0) :
    gramRotation (topRows (rotationMatrix r) h) = r := by
  refine Subtype.ext (Subtype.ext ?_)
  change crossMatrix (straightPairs 0 _) = rotationMatrix r
  rw [straightPairs_topRows_rotationMatrix, crossMatrix_topRows_rotationMatrix]

end HigherFusion

end
