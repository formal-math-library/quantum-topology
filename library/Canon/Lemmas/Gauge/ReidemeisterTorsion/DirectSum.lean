/-
The torsion of a direct sum of local systems.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Harmonic
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Value

/-!
# The torsion of a direct sum of local systems

Let the transition matrices `g` of a local system of rank `r` on a finite simplicial complex be
block diagonal, with the blocks `g₁` and `g₂` of the ranks `r₁` and `r₂`: the local system is
the direct sum of two local systems.  Then its cochain complex is the direct sum of their
cochain complexes: the coboundaries and the Laplacians are block diagonal.  When the second
summand has no cohomology and the cocycles `Z` lie in the first summand, the torsion is the
product of the torsion of the first summand in the basis `Z` and of the torsion of the second
summand.

* `Gauge.IsReidemeisterTorsion.sumIndex`: the indices of the cochains of a direct sum.
* `Gauge.IsReidemeisterTorsion.coboundary_submatrix_sumIndex`,
  `Gauge.IsReidemeisterTorsion.laplacian_submatrix_sumIndex`: the coboundaries and the Laplacians
  are block diagonal.
* `Gauge.IsReidemeisterTorsion.value_sumCochains`: the torsion is multiplicative.
-/

namespace Gauge

open scoped Matrix

namespace IsReidemeisterTorsion

variable {N r r₁ r₂ : ℕ} {R : Type*} [CommRing R]

/-- The indices of the cochains of degree `q` with coefficients of rank `r`, when the indices
`Fin r` of the frame are split into `Fin r₁` and `Fin r₂`: the cochains with coefficients of rank
`r₁` and those with coefficients of rank `r₂`. -/
def sumIndex (ε : Fin r₁ ⊕ Fin r₂ ≃ Fin r) (F : Finset (Finset (Fin N))) (q : ℕ) :
    (Face F q × Fin r₁) ⊕ (Face F q × Fin r₂) ≃ Face F q × Fin r :=
  (Equiv.prodSumDistrib (Face F q) (Fin r₁) (Fin r₂)).symm.trans
    ((Equiv.refl (Face F q)).prodCongr ε)

/-- The index of a cochain of the first summand. -/
theorem sumIndex_inl (ε : Fin r₁ ⊕ Fin r₂ ≃ Fin r) (F : Finset (Finset (Fin N))) (q : ℕ)
    (a : Face F q × Fin r₁) : sumIndex ε F q (Sum.inl a) = (a.1, ε (Sum.inl a.2)) :=
  rfl

/-- The index of a cochain of the second summand. -/
theorem sumIndex_inr (ε : Fin r₁ ⊕ Fin r₂ ≃ Fin r) (F : Finset (Finset (Fin N))) (q : ℕ)
    (a : Face F q × Fin r₂) : sumIndex ε F q (Sum.inr a) = (a.1, ε (Sum.inr a.2)) :=
  rfl

section Blocks

variable (ε : Fin r₁ ⊕ Fin r₂ ≃ Fin r) (F : Finset (Finset (Fin N)))
  {g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) R}
  {g₁ : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r₁) (Fin r₁) R}
  {g₂ : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r₂) (Fin r₂) R}

/-- **The coboundary of a direct sum.**  If the transition matrices are block diagonal, the
coboundary matrices are block diagonal, with the coboundary matrices of the two summands as
blocks. -/
theorem coboundary_submatrix_sumIndex
    (hg : ∀ s s', (g s s').submatrix ε ε = Matrix.fromBlocks (g₁ s s') 0 0 (g₂ s s'))
    (p q : ℕ) :
    (coboundary F g p q).submatrix (sumIndex ε F p) (sumIndex ε F q) =
      Matrix.fromBlocks (coboundary F g₁ p q) 0 0 (coboundary F g₂ p q) := by
  have h11 : ∀ s s' i j, g s s' (ε (Sum.inl i)) (ε (Sum.inl j)) = g₁ s s' i j := fun s s' i j =>
    congrFun (congrFun (hg s s') (Sum.inl i)) (Sum.inl j)
  have h12 : ∀ s s' i j, g s s' (ε (Sum.inl i)) (ε (Sum.inr j)) = 0 := fun s s' i j =>
    congrFun (congrFun (hg s s') (Sum.inl i)) (Sum.inr j)
  have h21 : ∀ s s' i j, g s s' (ε (Sum.inr i)) (ε (Sum.inl j)) = 0 := fun s s' i j =>
    congrFun (congrFun (hg s s') (Sum.inr i)) (Sum.inl j)
  have h22 : ∀ s s' i j, g s s' (ε (Sum.inr i)) (ε (Sum.inr j)) = g₂ s s' i j := fun s s' i j =>
    congrFun (congrFun (hg s s') (Sum.inr i)) (Sum.inr j)
  ext (a | a) (b | b)
  · simp only [Matrix.submatrix_apply, sumIndex_inl, Matrix.fromBlocks_apply₁₁, coboundary, h11]
  · simp only [Matrix.submatrix_apply, sumIndex_inl, sumIndex_inr, Matrix.fromBlocks_apply₁₂,
      coboundary, h12, mul_zero, ite_self, Finset.sum_const_zero, Matrix.zero_apply]
  · simp only [Matrix.submatrix_apply, sumIndex_inl, sumIndex_inr, Matrix.fromBlocks_apply₂₁,
      coboundary, h21, mul_zero, ite_self, Finset.sum_const_zero, Matrix.zero_apply]
  · simp only [Matrix.submatrix_apply, sumIndex_inr, Matrix.fromBlocks_apply₂₂, coboundary, h22]

/-- **The Laplacian of a direct sum.**  If the transition matrices are block diagonal, the
Laplacians are block diagonal, with the Laplacians of the two summands as blocks. -/
theorem laplacian_submatrix_sumIndex
    (hg : ∀ s s', (g s s').submatrix ε ε = Matrix.fromBlocks (g₁ s s') 0 0 (g₂ s s'))
    (q : ℕ) :
    (laplacian F g q).submatrix (sumIndex ε F q) (sumIndex ε F q) =
      Matrix.fromBlocks (laplacian F g₁ q) 0 0 (laplacian F g₂ q) := by
  have hC := coboundary_submatrix_sumIndex ε F hg
  have h : (laplacian F g q).submatrix (sumIndex ε F q) (sumIndex ε F q) =
      ((coboundary F g (q + 1) q).submatrix (sumIndex ε F (q + 1)) (sumIndex ε F q))ᵀ *
          (coboundary F g (q + 1) q).submatrix (sumIndex ε F (q + 1)) (sumIndex ε F q) +
        (coboundary F g q (q - 1)).submatrix (sumIndex ε F q) (sumIndex ε F (q - 1)) *
          ((coboundary F g q (q - 1)).submatrix (sumIndex ε F q) (sumIndex ε F (q - 1)))ᵀ := by
    rw [Matrix.transpose_submatrix, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv]
    rfl
  rw [h, hC, hC, Matrix.fromBlocks_transpose, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  unfold laplacian
  simp

end Blocks

section Cochains

variable (ε : Fin r₁ ⊕ Fin r₂ ≃ Fin r) (F : Finset (Finset (Fin N))) {k : ℕ → ℕ}

/-- Cochains with coefficients in the first summand of a direct sum, as cochains with
coefficients in the direct sum: the columns of `Z₁ q`, extended by zero on the second summand. -/
def sumCochains (Z₁ : ∀ q, Matrix (Face F q × Fin r₁) (Fin (k q)) ℝ) (q : ℕ) :
    Matrix (Face F q × Fin r) (Fin (k q)) ℝ :=
  (Matrix.fromRows (Z₁ q) (0 : Matrix (Face F q × Fin r₂) (Fin (k q)) ℝ)).submatrix
    (sumIndex ε F q).symm id

/-- In the indices of the direct sum, the cochains `sumCochains ε F Z₁ q` are `Z₁ q` on the
first summand and zero on the second. -/
theorem sumCochains_submatrix (Z₁ : ∀ q, Matrix (Face F q × Fin r₁) (Fin (k q)) ℝ) (q : ℕ) :
    (sumCochains ε F Z₁ q).submatrix (sumIndex ε F q) id =
      Matrix.fromRows (Z₁ q) (0 : Matrix (Face F q × Fin r₂) (Fin (k q)) ℝ) := by
  unfold sumCochains
  rw [Matrix.submatrix_submatrix]
  simp

/-- The entries of `sumCochains ε F Z₁ q` on the first summand are those of `Z₁ q`. -/
theorem sumCochains_apply_inl (Z₁ : ∀ q, Matrix (Face F q × Fin r₁) (Fin (k q)) ℝ) (q : ℕ)
    (s : Face F q) (i : Fin r₁) (j : Fin (k q)) :
    sumCochains ε F Z₁ q (s, ε (Sum.inl i)) j = Z₁ q (s, i) j :=
  congrFun (congrFun (sumCochains_submatrix ε F Z₁ q) (Sum.inl (s, i))) j

/-- The entries of `sumCochains ε F Z₁ q` on the second summand vanish. -/
theorem sumCochains_apply_inr (Z₁ : ∀ q, Matrix (Face F q × Fin r₁) (Fin (k q)) ℝ) (q : ℕ)
    (s : Face F q) (i : Fin r₂) (j : Fin (k q)) :
    sumCochains ε F Z₁ q (s, ε (Sum.inr i)) j = 0 :=
  congrFun (congrFun (sumCochains_submatrix ε F Z₁ q) (Sum.inr (s, i))) j

variable {g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ}
  {g₁ : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r₁) (Fin r₁) ℝ}
  {g₂ : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r₂) (Fin r₂) ℝ}

/-- Cocycles of the first summand are cocycles of the direct sum. -/
theorem coboundary_mul_sumCochains
    (hg : ∀ s s', (g s s').submatrix ε ε = Matrix.fromBlocks (g₁ s s') 0 0 (g₂ s s'))
    (Z₁ : ∀ q, Matrix (Face F q × Fin r₁) (Fin (k q)) ℝ) {p q : ℕ}
    (h : coboundary F g₁ p q * Z₁ q = 0) : coboundary F g p q * sumCochains ε F Z₁ q = 0 := by
  have h1 : (coboundary F g p q * sumCochains ε F Z₁ q).submatrix (sumIndex ε F p) id = 0 := by
    rw [← Matrix.submatrix_mul_equiv _ _ _ (sumIndex ε F q) _,
      coboundary_submatrix_sumIndex ε F hg, sumCochains_submatrix,
      Matrix.fromBlocks_mul_fromRows, h]
    simp
  ext a j
  have h2 := congrFun (congrFun h1 ((sumIndex ε F p).symm a)) j
  simpa using h2

/-- Cochains of the first summand that are orthogonal to its coboundaries are orthogonal to the
coboundaries of the direct sum. -/
theorem transpose_coboundary_mul_sumCochains
    (hg : ∀ s s', (g s s').submatrix ε ε = Matrix.fromBlocks (g₁ s s') 0 0 (g₂ s s'))
    (Z₁ : ∀ q, Matrix (Face F q × Fin r₁) (Fin (k q)) ℝ) {p q : ℕ}
    (h : (coboundary F g₁ q p)ᵀ * Z₁ q = 0) :
    (coboundary F g q p)ᵀ * sumCochains ε F Z₁ q = 0 := by
  have h1 : ((coboundary F g q p)ᵀ * sumCochains ε F Z₁ q).submatrix (sumIndex ε F p) id =
      0 := by
    rw [← Matrix.submatrix_mul_equiv _ _ _ (sumIndex ε F q) _, ← Matrix.transpose_submatrix,
      coboundary_submatrix_sumIndex ε F hg, sumCochains_submatrix, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_mul_fromRows, h]
    simp
  ext a j
  have h2 := congrFun (congrFun h1 ((sumIndex ε F p).symm a)) j
  simpa using h2

/-- The Gram matrix of cochains of the first summand is the same in the direct sum. -/
theorem transpose_mul_sumCochains (Z₁ : ∀ q, Matrix (Face F q × Fin r₁) (Fin (k q)) ℝ) (q : ℕ) :
    (sumCochains ε F Z₁ q)ᵀ * sumCochains ε F Z₁ q = (Z₁ q)ᵀ * Z₁ q := by
  have h := Matrix.submatrix_mul_equiv (sumCochains ε F Z₁ q)ᵀ (sumCochains ε F Z₁ q) id
    (sumIndex ε F q) id
  rw [Matrix.submatrix_id_id, ← Matrix.transpose_submatrix, sumCochains_submatrix,
    Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows] at h
  rw [← h]
  simp

/-- The determinant of `Δ_q + Z_q Z_qᵀ` for a direct sum, with cochains in the first summand, is
the product of this determinant for the first summand and of the determinant of the Laplacian
of the second summand. -/
theorem det_laplacian_add_sumCochains
    (hg : ∀ s s', (g s s').submatrix ε ε = Matrix.fromBlocks (g₁ s s') 0 0 (g₂ s s'))
    (Z₁ : ∀ q, Matrix (Face F q × Fin r₁) (Fin (k q)) ℝ) (q : ℕ) :
    (laplacian F g q + sumCochains ε F Z₁ q * (sumCochains ε F Z₁ q)ᵀ).det =
      (laplacian F g₁ q + Z₁ q * (Z₁ q)ᵀ).det * (laplacian F g₂ q).det := by
  have h1 : (laplacian F g q + sumCochains ε F Z₁ q * (sumCochains ε F Z₁ q)ᵀ).submatrix
      (sumIndex ε F q) (sumIndex ε F q) =
      Matrix.fromBlocks (laplacian F g₁ q + Z₁ q * (Z₁ q)ᵀ) 0 0 (laplacian F g₂ q) := by
    have h2 : (sumCochains ε F Z₁ q * (sumCochains ε F Z₁ q)ᵀ).submatrix
        (sumIndex ε F q) (sumIndex ε F q) =
        Matrix.fromBlocks (Z₁ q * (Z₁ q)ᵀ) 0 0 0 := by
      have h3 := Matrix.submatrix_mul_equiv (sumCochains ε F Z₁ q) (sumCochains ε F Z₁ q)ᵀ
        (sumIndex ε F q) (Equiv.refl _) (sumIndex ε F q)
      rw [← h3]
      change (sumCochains ε F Z₁ q).submatrix (sumIndex ε F q) id *
        (sumCochains ε F Z₁ q)ᵀ.submatrix id (sumIndex ε F q) = _
      rw [← Matrix.transpose_submatrix, sumCochains_submatrix, Matrix.transpose_fromRows,
        Matrix.fromRows_mul_fromCols]
      simp
    have h4 : (laplacian F g q + sumCochains ε F Z₁ q * (sumCochains ε F Z₁ q)ᵀ).submatrix
        (sumIndex ε F q) (sumIndex ε F q) =
        (laplacian F g q).submatrix (sumIndex ε F q) (sumIndex ε F q) +
          (sumCochains ε F Z₁ q * (sumCochains ε F Z₁ q)ᵀ).submatrix
            (sumIndex ε F q) (sumIndex ε F q) := rfl
    rw [h4, h2, laplacian_submatrix_sumIndex ε F hg, Matrix.fromBlocks_add]
    simp
  rw [← Matrix.det_submatrix_equiv_self (sumIndex ε F q), h1, Matrix.det_fromBlocks_zero₂₁]

/-- **The torsion of a direct sum.**  Let the transition matrices `g` be block diagonal with the
blocks `g₁` and `g₂`, and let the cocycles be those of the first summand, `Z₁`.  Then the
torsion is the product of the torsion of the first summand in the basis `Z₁` and of the torsion
of the second summand, taken without cohomology. -/
theorem value_sumCochains
    (hg : ∀ s s', (g s s').submatrix ε ε = Matrix.fromBlocks (g₁ s s') 0 0 (g₂ s s'))
    (Z₁ : ∀ q, Matrix (Face F q × Fin r₁) (Fin (k q)) ℝ) :
    value F g (sumCochains ε F Z₁) = value F g₁ Z₁ * value (k := 0) F g₂ 0 := by
  rw [value_zero]
  unfold value
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [det_laplacian_add_sumCochains ε F hg, transpose_mul_sumCochains,
    Real.mul_rpow (posSemidef_laplacian_add F g₁ q (Z₁ q)).det_nonneg
      (posSemidef_laplacian F g₂ q).det_nonneg]
  ring

end Cochains

end IsReidemeisterTorsion

end Gauge
