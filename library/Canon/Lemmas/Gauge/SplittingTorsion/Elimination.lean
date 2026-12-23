/-
Eliminating two blocks from a complex of four terms.
-/
import Canon.Lemmas.Gauge.SplittingTorsion.FourTerm
import Mathlib.Data.Matrix.Block

/-!
# Elimination in a complex of four terms

* `Gauge.SplittingTorsion.fourTermTorsion_eq_of_elimination`: a square block `U` of `d₀` and a
  square block `W` of `d₂` with determinants of square `1` can be removed.  The first matrix
  becomes its kept block composed with the extension `E` of the kept cochains on which `U` sees
  nothing, the last one dually.

For the complex of a triangulation the blocks are a spanning tree of the graph and one of the
dual graph, and the complex that is left is that of a Heegaard splitting.
-/

open Matrix

noncomputable section

namespace Gauge.SplittingTorsion

variable {a b c d P Q : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype d] [Fintype P]
  [Fintype Q] [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq d] [DecidableEq P]
  [DecidableEq Q]

/-- The columns added in each degree by the elimination of two blocks. -/
def eliminationColumns : ∀ n, Matrix (FourTerm (a ⊕ P) (b ⊕ P) (c ⊕ Q) (d ⊕ Q) n)
    (FourTerm Empty P Empty Q n) ℝ
  | 1 => fromRows 0 1
  | 3 => fromRows 0 1
  | 0 => 0
  | 2 => 0
  | _ + 4 => 0

/-- The indices of a complex of four terms split into those kept and those of the two eliminated
blocks. -/
def eliminationEquiv : ∀ n, FourTerm a b c d n ⊕
    (FourTerm Empty P Empty Q (n + 1) ⊕ FourTerm Empty P Empty Q n) ≃
      FourTerm (a ⊕ P) (b ⊕ P) (c ⊕ Q) (d ⊕ Q) n
  | 0 => Equiv.sumCongr (Equiv.refl a) (Equiv.sumEmpty P Empty)
  | 1 => Equiv.sumCongr (Equiv.refl b) (Equiv.emptySum Empty P)
  | 2 => Equiv.sumCongr (Equiv.refl c) (Equiv.sumEmpty Q Empty)
  | 3 => Equiv.sumCongr (Equiv.refl d) (Equiv.emptySum Empty Q)
  | _ + 4 =>
    { toFun := Sum.elim id (Sum.elim id id)
      invFun := Sum.inl
      left_inv := fun x => by rcases x with x | x | x <;> exact x.elim
      right_inv := fun x => x.elim }

/-- **Elimination of two blocks.**  In an acyclic complex of four terms let `U` be a block of
`d₀` and `W` one of `d₂`, both with determinant of square `1`, and let `A₁₀ + U E = 0` and
`C₀₁ + K W = 0`.  The torsion is that of the complex with the coboundaries `A₀₀ + A₀₁ E`, the
kept block of `d₁` and `C₀₀ + K C₁₀`. -/
theorem fourTermTorsion_eq_of_elimination (A₀₀ : Matrix b a ℝ) (A₀₁ : Matrix b P ℝ)
    (A₁₀ : Matrix P a ℝ) (U : Matrix P P ℝ) (X : Matrix c b ℝ) (X' : Matrix c P ℝ)
    (Y : Matrix Q b ℝ) (Y' : Matrix Q P ℝ) (C₀₀ : Matrix d c ℝ) (C₀₁ : Matrix d Q ℝ)
    (C₁₀ : Matrix Q c ℝ) (W : Matrix Q Q ℝ) (E : Matrix P a ℝ) (K : Matrix d Q ℝ)
    (hU : U.det * U.det = 1) (hW : W.det * W.det = 1) (hE : A₁₀ + U * E = 0)
    (hK : C₀₁ + K * W = 0)
    (h₁ : fromBlocks X X' Y Y' * fromBlocks A₀₀ A₀₁ A₁₀ U = 0)
    (h₂ : fromBlocks C₀₀ C₀₁ C₁₀ W * fromBlocks X X' Y Y' = 0) :
    fourTermTorsion (fromBlocks A₀₀ A₀₁ A₁₀ U) (fromBlocks X X' Y Y')
        (fromBlocks C₀₀ C₀₁ C₁₀ W) =
      fourTermTorsion (A₀₀ + A₀₁ * E) X (C₀₀ + K * C₁₀) := by
  have hU' : IsUnit U.det := IsUnit.of_mul_eq_one _ hU
  have hA : A₁₀ = -(U * E) := eq_neg_of_add_eq_zero_left hE
  have hC : C₀₁ = -(K * W) := eq_neg_of_add_eq_zero_left hK
  have e₁ := h₁
  rw [fromBlocks_multiply, ← fromBlocks_zero, fromBlocks_inj] at e₁
  have e₂ := h₂
  rw [fromBlocks_multiply, ← fromBlocks_zero, fromBlocks_inj] at e₂
  obtain ⟨e1a, e1b, -, -⟩ := e₁
  obtain ⟨e2a, -, e2c, -⟩ := e₂
  have hX : X * A₀₁ = -(X' * U) := eq_neg_of_add_eq_zero_left e1b
  have hY : W * Y = -(C₁₀ * X) := eq_neg_of_add_eq_zero_right e2c
  have g1 : X * (A₀₀ + A₀₁ * E) = 0 := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hX, Matrix.neg_mul, Matrix.mul_assoc,
      ← Matrix.mul_neg, ← hA]
    exact e1a
  have g2 : (C₀₀ + K * C₁₀) * X = 0 := by
    rw [Matrix.add_mul, Matrix.mul_assoc, ← neg_neg (C₁₀ * X), ← hY, Matrix.mul_neg,
      ← Matrix.mul_assoc, ← Matrix.neg_mul, ← hC]
    exact e2a
  -- the map of the kept complex
  set m := fourTermDifferential (A₀₀ + A₀₁ * E) X (C₀₀ + K * C₁₀) with hm
  set M := fourTermDifferential (fromBlocks A₀₀ A₀₁ A₁₀ U) (fromBlocks X X' Y Y')
    (fromBlocks C₀₀ C₀₁ C₁₀ W) with hM
  let P' : ∀ n, Matrix (FourTerm (a ⊕ P) (b ⊕ P) (c ⊕ Q) (d ⊕ Q) n) (FourTerm a b c d n) ℝ :=
    fun n => match n with
      | 0 => fromRows 1 0
      | 1 => fromRows 1 (-(Uᵀ⁻¹ * A₀₁ᵀ))
      | 2 => fromRows 1 0
      | 3 => fromRows 1 Kᵀ
      | _ + 4 => 0
  have hUt : IsUnit Uᵀ.det := by rwa [Matrix.det_transpose]
  have hP : ∀ n, M n * P' (n + 1) = P' n * m n := by
    rintro (_ | _ | _ | n)
    · show (fromBlocks A₀₀ A₀₁ A₁₀ U)ᵀ * fromRows (1 : Matrix b b ℝ) (-(Uᵀ⁻¹ * A₀₁ᵀ)) =
        fromRows (1 : Matrix a a ℝ) 0 * (A₀₀ + A₀₁ * E)ᵀ
      rw [fromBlocks_transpose, fromBlocks_mul_fromRows, fromRows_mul, hA]
      congr 1
      · simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hUt]
      · simp [Matrix.mul_nonsing_inv_cancel_left _ _ hUt]
    · show (fromBlocks X X' Y Y')ᵀ * fromRows (1 : Matrix c c ℝ) (0 : Matrix Q c ℝ) =
        fromRows (1 : Matrix b b ℝ) (-(Uᵀ⁻¹ * A₀₁ᵀ)) * Xᵀ
      rw [fromBlocks_transpose, fromBlocks_mul_fromRows, fromRows_mul]
      congr 1
      · simp
      · rw [Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.neg_mul, Matrix.mul_assoc,
          ← transpose_mul, hX, transpose_neg, Matrix.mul_neg, neg_neg, transpose_mul,
          Matrix.nonsing_inv_mul_cancel_left _ _ hUt]
    · show (fromBlocks C₀₀ C₀₁ C₁₀ W)ᵀ * fromRows (1 : Matrix d d ℝ) Kᵀ =
        fromRows (1 : Matrix c c ℝ) 0 * (C₀₀ + K * C₁₀)ᵀ
      rw [fromBlocks_transpose, fromBlocks_mul_fromRows, fromRows_mul, hC]
      congr 1
      · simp
      · simp
    · exact (Matrix.zero_mul _).trans (Matrix.mul_zero _).symm
  have : IsEmpty (FourTerm Empty P Empty Q 0) := inferInstanceAs (IsEmpty Empty)
  have hdet : ∀ n, ((fromCols (P' n) (fromCols (M n * eliminationColumns (n + 1))
      (eliminationColumns n))).submatrix id (eliminationEquiv (a := a) (b := b) (c := c) (d := d)
        (P := P) (Q := Q) n).symm).det *
      ((fromCols (P' n) (fromCols (M n * eliminationColumns (n + 1))
      (eliminationColumns n))).submatrix id (eliminationEquiv (a := a) (b := b) (c := c) (d := d)
        (P := P) (Q := Q) n).symm).det = 1 := by
    rintro (_ | _ | _ | _ | n)
    · have h : (fromCols (P' 0) (fromCols (M 0 * eliminationColumns (0 + 1))
          (eliminationColumns 0))).submatrix id (eliminationEquiv (a := a) (b := b) (c := c)
            (d := d) (P := P) (Q := Q) 0).symm = fromBlocks 1 A₁₀ᵀ 0 Uᵀ := by
        show (fromCols (fromRows (1 : Matrix a a ℝ) 0)
          (fromCols ((fromBlocks A₀₀ A₀₁ A₁₀ U)ᵀ * fromRows 0 1) 0)).submatrix id
            (Equiv.sumCongr (Equiv.refl a) (Equiv.sumEmpty P Empty)).symm = _
        rw [fromBlocks_transpose, fromBlocks_mul_fromRows]
        ext (i | i) (j | j) <;> simp
      rw [h, det_fromBlocks_zero₂₁, det_one, one_mul]
      rw [Matrix.det_transpose]
      exact hU
    · have h : (fromCols (P' 1) (fromCols (M 1 * eliminationColumns (1 + 1))
          (eliminationColumns 1))).submatrix id (eliminationEquiv (a := a) (b := b) (c := c)
            (d := d) (P := P) (Q := Q) 1).symm = fromBlocks 1 0 (-(Uᵀ⁻¹ * A₀₁ᵀ)) 1 := by
        show (fromCols (fromRows (1 : Matrix b b ℝ) (-(Uᵀ⁻¹ * A₀₁ᵀ)))
          (fromCols ((fromBlocks X X' Y Y')ᵀ * (0 : Matrix (c ⊕ Q) Empty ℝ))
            (fromRows 0 1))).submatrix id
            (Equiv.sumCongr (Equiv.refl b) (Equiv.emptySum Empty P)).symm = _
        ext (i | i) (j | j) <;> simp
      rw [h, det_fromBlocks_zero₁₂, det_one, det_one, one_mul]
      exact mul_one 1
    · have h : (fromCols (P' 2) (fromCols (M 2 * eliminationColumns (2 + 1))
          (eliminationColumns 2))).submatrix id (eliminationEquiv (a := a) (b := b) (c := c)
            (d := d) (P := P) (Q := Q) 2).symm = fromBlocks 1 C₁₀ᵀ 0 Wᵀ := by
        show (fromCols (fromRows (1 : Matrix c c ℝ) 0)
          (fromCols ((fromBlocks C₀₀ C₀₁ C₁₀ W)ᵀ * fromRows 0 1) 0)).submatrix id
            (Equiv.sumCongr (Equiv.refl c) (Equiv.sumEmpty Q Empty)).symm = _
        rw [fromBlocks_transpose, fromBlocks_mul_fromRows]
        ext (i | i) (j | j) <;> simp
      rw [h, det_fromBlocks_zero₂₁, det_one, one_mul]
      rw [Matrix.det_transpose]
      exact hW
    · have h : (fromCols (P' 3) (fromCols (M 3 * eliminationColumns (3 + 1))
          (eliminationColumns 3))).submatrix id (eliminationEquiv (a := a) (b := b) (c := c)
            (d := d) (P := P) (Q := Q) 3).symm = fromBlocks 1 0 Kᵀ 1 := by
        show (fromCols (fromRows (1 : Matrix d d ℝ) Kᵀ)
          (fromCols ((0 : Matrix (d ⊕ Q) Empty ℝ) * (0 : Matrix Empty Empty ℝ))
            (fromRows 0 1))).submatrix id
            (Equiv.sumCongr (Equiv.refl d) (Equiv.emptySum Empty Q)).symm = _
        ext (i | i) (j | j) <;> simp
      rw [h, det_fromBlocks_zero₁₂, det_one, det_one, one_mul]
      exact mul_one 1
    · rw [@Matrix.det_isEmpty _ _ _ _ _ (inferInstanceAs (IsEmpty Empty))]
      exact mul_one 1
  have hmM := fourTermDifferential_mul g1 g2
  have hMM := fourTermDifferential_mul h₁ h₂
  let e := fun n => Fintype.equivFin (FourTerm a b c d n)
  let e' := fun n => Fintype.equivFin (FourTerm (a ⊕ P) (b ⊕ P) (c ⊕ Q) (d ⊕ Q) n)
  have hz : ∀ i, 3 < i → Fintype.card (FourTerm (a ⊕ P) (b ⊕ P) (c ⊕ Q) (d ⊕ Q) i) = 0 := by
    intro i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 4 := ⟨i - 4, by omega⟩
    rfl
  obtain ⟨hiff, habs⟩ := Torsion.abs_acyclicTorsion_eq_of_expansion_matrix m hmM M hMM P' hP
    eliminationColumns eliminationEquiv hdet e e' 3 hz
  by_cases hC : (Torsion.matrixComplex _ hmM).Acyclic
  · rw [fourTermTorsion_eq h₁ h₂ (hiff.2 hC) e', fourTermTorsion_eq g1 g2 hC e]
    exact congrArg (·⁻¹) (habs hC)
  · rw [fourTermTorsion, dif_pos ⟨h₁, h₂⟩, if_neg fun h => hC (hiff.1 h), fourTermTorsion,
      dif_pos ⟨g1, g2⟩, if_neg hC]

end Gauge.SplittingTorsion
