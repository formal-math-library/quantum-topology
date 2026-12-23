/-
The based chain complex of the presentation of a Seifert group with three exceptional fibres,
with coefficients in a representation by rotations of 3-space.
-/
import Canon.Lemmas.Gauge.SeifertTorsion.Rotation
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The complex of a Seifert group with three exceptional fibres

Let `⟨x₁, x₂, x₃, h | h central, xᵢ ^ qᵢ h ^ pᵢ, x₁ x₂ x₃⟩` act on `ℝ³` with `h` trivial and `xᵢ`
by the transpose of a rotation `Pᵢ`, so that `P₂ P₁ P₃ = 1`.  The manifold is a product over the
pants, with one cell of dimension `0`, cells `x₁, x₂, h` of dimension `1` and tori `t₁, t₂` of
dimension `2`, glued to three solid tori, each of which adds a disc and a ball.  Writing the
chains as column vectors, the Fox derivatives give the three boundary matrices defined here.

* `Gauge.SeifertTorsion.boundaryOne`, `Gauge.SeifertTorsion.boundaryTwo`,
  `Gauge.SeifertTorsion.boundaryThree`: the boundary matrices.
* `Gauge.SeifertTorsion.boundaryOne_mul_boundaryTwo`,
  `Gauge.SeifertTorsion.boundaryTwo_mul_boundaryThree`: they form a complex.
-/

open Matrix

namespace Gauge.SeifertTorsion

variable {m n : Type*}

/-- Three blocks of columns put side by side, the column `(v, i)` being column `v` of block `i`. -/
def concat (F : Fin 3 → Matrix m (Fin 3) ℝ) : Matrix m (Fin 3 × Fin 3) ℝ :=
  of fun x vi => F vi.2 x vi.1

/-- The three axes, each in its own block. -/
def axisMatrix (a : Fin 3 → Fin 3 → ℝ) : Matrix (Fin 3 × Fin 3) (Fin 3) ℝ :=
  of fun vi j => if vi.2 = j then a j vi.1 else 0

/-- The Fox row of the two free generators. -/
def foxRow (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  fromCols (P 0 - 1) (P 1 - 1)

/-- The Fox derivatives of the three boundary loops `x₁`, `x₂` and `(x₁ x₂)⁻¹` of the pants. -/
def loops (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 × Fin 3) ℝ :=
  concat ![fromRows 1 0, fromRows 0 1, fromRows (-P 2) (-(P 0 * P 2))]

/-- The sum of the first `k` powers in each block. -/
def powerSums (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3 → ℕ) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  blockDiagonal fun i => ∑ l ∈ Finset.range (k i), P i ^ l

/-- The boundary from cells of dimension `1` to the cell of dimension `0`. -/
def boundaryOne (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) ℝ :=
  fromCols (foxRow P) 0

/-- The boundary from the two tori and the three discs to the cells of dimension `1`. -/
def boundaryTwo (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (q : Fin 3 → ℕ) (p : Fin 3 → ℤ) :
    Matrix ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) ((Fin 3 ⊕ Fin 3) ⊕ Fin 3 × Fin 3) ℝ :=
  fromBlocks 0 (loops P * powerSums P q) (foxRow P) (concat fun i => (p i : ℝ) • 1)

/-- The boundary from the three balls, for a core `xᵢ ^ cᵢ` up to the fibre.  The numbers `dᵢ`
make `pᵢ cᵢ - dᵢ qᵢ = ±1`; they need not be integral. -/
def boundaryThree (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (q c : Fin 3 → ℕ) (p : Fin 3 → ℤ)
    (d : Fin 3 → ℝ) :
    Matrix ((Fin 3 ⊕ Fin 3) ⊕ Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  fromRows
    (-(loops P * blockDiagonal fun i => (p i : ℝ) • ∑ l ∈ Finset.range (c i), P i ^ l -
      d i • ∑ l ∈ Finset.range (q i), P i ^ l))
    (blockDiagonal fun i => P i ^ c i - 1)

/-- A matrix times three blocks of columns. -/
theorem mul_concat [Fintype m] (E : Matrix n m ℝ) (F : Fin 3 → Matrix m (Fin 3) ℝ) :
    E * concat F = concat fun i => E * F i := by
  ext x vi
  simp [concat, Matrix.mul_apply]

/-- Three blocks of columns times a block diagonal matrix. -/
theorem concat_mul_blockDiagonal (F : Fin 3 → Matrix m (Fin 3) ℝ)
    (G : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) :
    concat F * blockDiagonal G = concat fun i => F i * G i := by
  ext x ⟨v, i⟩
  simp [concat, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]

/-- The product with the axes picks the image of each axis. -/
theorem concat_mul_axisMatrix (F : Fin 3 → Matrix m (Fin 3) ℝ) (a : Fin 3 → Fin 3 → ℝ) :
    concat F * axisMatrix a = of fun x j => (F j *ᵥ a j) x := by
  ext x j
  simp [concat, axisMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]

/-- A block diagonal matrix that scales each axis. -/
theorem blockDiagonal_mul_axisMatrix {G : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ}
    {a : Fin 3 → Fin 3 → ℝ} {t : Fin 3 → ℝ} (h : ∀ i, G i *ᵥ a i = t i • a i) :
    blockDiagonal G * axisMatrix a = axisMatrix a * diagonal t := by
  ext ⟨v, i⟩ j
  rw [mul_diagonal]
  rcases eq_or_ne i j with rfl | hij
  · have := congrFun (h i) v
    simp [Matrix.mulVec, dotProduct] at this
    simp [axisMatrix, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, this, mul_comm]
  · simp [axisMatrix, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, hij]

/-- The transposed axes times a block diagonal matrix that kills them from the left. -/
theorem transpose_axisMatrix_mul_blockDiagonal {G : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ}
    {a : Fin 3 → Fin 3 → ℝ} (h : ∀ i, a i ᵥ* G i = 0) :
    (axisMatrix a)ᵀ * blockDiagonal G = 0 := by
  ext j ⟨v, i⟩
  rcases eq_or_ne i j with rfl | hij
  · have := congrFun (h i) v
    simp [Matrix.vecMul, dotProduct] at this
    simp [axisMatrix, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, this]
  · simp [axisMatrix, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, hij]

/-- The rank one matrices on the axes, block by block. -/
theorem axisMatrix_mul_diagonal_mul_transpose (a : Fin 3 → Fin 3 → ℝ) (t : Fin 3 → ℝ) :
    axisMatrix a * diagonal t * (axisMatrix a)ᵀ =
      blockDiagonal fun i => t i • vecMulVec (a i) (a i) := by
  ext ⟨v, i⟩ ⟨w, j⟩
  simp [axisMatrix, Matrix.mul_apply, blockDiagonal_apply, vecMulVec_apply]
  split_ifs with hij
  · subst hij
    rw [diagonal_apply_eq]
    ring
  · rw [diagonal_apply_ne _ hij, mul_zero, zero_mul]

/-- The axes are orthonormal columns. -/
theorem transpose_axisMatrix_mul_axisMatrix {a : Fin 3 → Fin 3 → ℝ}
    (h : ∀ i, a i ⬝ᵥ a i = 1) : (axisMatrix a)ᵀ * axisMatrix a = 1 := by
  ext j k
  rcases eq_or_ne j k with rfl | hjk
  · simpa [axisMatrix, Matrix.mul_apply, Fintype.sum_prod_type, dotProduct] using h j
  · simp [axisMatrix, Matrix.mul_apply, Fintype.sum_prod_type, hjk, hjk.symm]

variable {P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ} {a : Fin 3 → Fin 3 → ℝ} {q : Fin 3 → ℕ}

/-- The Fox row takes each boundary loop `y` to `y - 1`. -/
theorem foxRow_mul_loops (hP : P 1 * P 0 * P 2 = 1) :
    foxRow P * loops P = concat fun i => P i - 1 := by
  rw [loops, mul_concat]
  congr 1
  funext i
  fin_cases i
  · simp [foxRow, fromCols_mul_fromRows]
  · simp [foxRow, fromCols_mul_fromRows]
  · simp [foxRow, fromCols_mul_fromRows, Matrix.sub_mul, ← Matrix.mul_assoc]
    rw [hP]

/-- The Fox row on block diagonal combinations of the loops. -/
theorem foxRow_mul_loops_mul_blockDiagonal (hP : P 1 * P 0 * P 2 = 1)
    (G : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) :
    foxRow P * (loops P * blockDiagonal G) = concat fun i => (P i - 1) * G i := by
  rw [← Matrix.mul_assoc, foxRow_mul_loops hP, concat_mul_blockDiagonal]

/-- The first two boundary matrices compose to zero. -/
theorem boundaryOne_mul_boundaryTwo (hP : P 1 * P 0 * P 2 = 1) (hq : ∀ i, P i ^ q i = 1)
    (p : Fin 3 → ℤ) : boundaryOne P * boundaryTwo P q p = 0 := by
  rw [boundaryOne, boundaryTwo, fromCols_mul_fromBlocks]
  simp [powerSums, foxRow_mul_loops_mul_blockDiagonal hP, mul_geom_sum, hq]
  ext x y
  rcases y with y | y <;> simp [concat]

/-- The last two boundary matrices compose to zero. -/
theorem boundaryTwo_mul_boundaryThree (hP : P 1 * P 0 * P 2 = 1) (hq : ∀ i, P i ^ q i = 1)
    (c : Fin 3 → ℕ) (p : Fin 3 → ℤ) (d : Fin 3 → ℝ) :
    boundaryTwo P q p * boundaryThree P q c p d = 0 := by
  have hN : ∀ i, (∑ l ∈ Finset.range (q i), P i ^ l) * (P i ^ c i - 1) = 0 := by
    intro i
    rw [← geom_sum_mul (P i) (c i), ← Matrix.mul_assoc]
    rw [(Commute.sum_left _ _ _ fun l _ => Commute.sum_right _ _ _ fun k _ =>
      Commute.pow_pow_self (P i) l k).eq, Matrix.mul_assoc, geom_sum_mul, hq, sub_self,
      Matrix.mul_zero]
  rw [boundaryTwo, boundaryThree, fromBlocks_mul_fromRows, Matrix.zero_mul, zero_add]
  refine (congrArg₂ fromRows ?_ ?_).trans fromRows_zero
  · rw [powerSums, Matrix.mul_assoc, ← blockDiagonal_mul]
    simp [hN]
    rw [show (fun _ : Fin 3 => (0 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 from rfl, blockDiagonal_zero,
      Matrix.mul_zero]
  · rw [Matrix.mul_neg, foxRow_mul_loops_mul_blockDiagonal hP, concat_mul_blockDiagonal]
    ext x ⟨v, i⟩
    simp [concat, Matrix.mul_sub, mul_geom_sum, hq]

end Gauge.SeifertTorsion
