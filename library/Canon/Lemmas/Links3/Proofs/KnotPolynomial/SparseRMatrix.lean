import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.Basis
import Canon.Lemmas.Links3.Proofs.CableFormula.BraidAction
import Canon.Lemmas.Links3.Proofs.KnotPolynomial.WordMatrix
import Canon.Lemmas.StandardForms.JimboHecke.Operators
import Canon.QuantumGroup.JimboRMatrix

/-!
# The R-matrix of the state sums modulo 101 and its braid operators

A proof in the library evaluates state sums of braid words by the kernel.  It lists the columns of
the R-matrix of `sl_4` at `2` modulo `101`, those of its inverse, and those of the operators of the
letters of a braid word, as sparse vectors.  The first is Jimbo's R-matrix, and the last are the
operators of the generators in the braid group representation of an R-matrix.

## Main results

In the namespace `Published3.Links.SparseRMatrix`:

* `toMatrix_jimboRMatrix`: the matrix `slR` is Jimbo's R-matrix.
* `toMatrix_jimboRMatrix_two`: the columns `crossCol` are those of Jimbo's R-matrix.
* `inv_toMatrix_jimboRMatrix_two`: the columns `crossInvCol` are those of its inverse.
* `col_letterCol`: the columns `letterCol` are those of the generators in the representation.
-/

open LinkPoly.MortonCromwell LinkPoly.MortonCromwell.Sparse TensorProduct TuraevBraid

noncomputable section

namespace Published3.Links.SparseRMatrix

/-- The basis `e_a ⊗ e_b` of the tensor square. -/
abbrev pairBasis (K : Type*) [CommRing K] (N : ℕ) :
    Module.Basis (Fin N × Fin N) K ((Fin N → K) ⊗[K] (Fin N → K)) :=
  (Pi.basisFun K (Fin N)).tensorProduct (Pi.basisFun K (Fin N))

/-- **The matrix of Jimbo's R-matrix** in the basis `e_a ⊗ e_b` is `slR`. -/
theorem toMatrix_jimboRMatrix {K : Type*} [Field K] (q : Kˣ) (N : ℕ) :
    LinearMap.toMatrix (pairBasis K N) (pairBasis K N) (QuantumGroup.jimboRMatrix q N) =
      slR (q : K) := by
  ext x y
  have hb (a b : Fin N) : (pairBasis K N).repr
      (Pi.basisFun K (Fin N) a ⊗ₜ[K] Pi.basisFun K (Fin N) b) x = if x = (a, b) then 1 else 0 := by
    rw [← Module.Basis.tensorProduct_apply, Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  rw [LinearMap.toMatrix_apply, QuantumGroup.jimboRMatrix, Module.Basis.constr_basis, slR]
  obtain ⟨c, d⟩ := y
  rcases lt_trichotomy c d with h | rfl | h
  · rw [if_neg h.ne, if_neg h.not_gt, add_zero, hb]
    simp [h.ne, h.not_gt]
  · rw [if_pos rfl, map_smul, Finsupp.smul_apply, hb]
    simp
  · rw [if_neg h.ne', if_pos h, map_add, Finsupp.add_apply, map_smul, Finsupp.smul_apply, hb, hb]
    simp [h.ne', h]

variable {K : Type*} [Field K]

/-- The matrix `slR'` is the inverse of `slR`. -/
theorem slR_mul_slR' (q : Kˣ) (N : ℕ) :
    (slR (q : K) * slR' (q : K) : Matrix (Fin N × Fin N) (Fin N × Fin N) K) = 1 := by
  have h := congrArg (LinearMap.toMatrix (pairBasis K N) (pairBasis K N))
    (StandardForms.JimboHecke.scaled_mul_self q 1 N)
  simp only [Units.val_one, one_smul, one_mul, map_add, map_smul, LinearMap.toMatrix_mul,
    toMatrix_jimboRMatrix, LinearMap.toMatrix_one, Units.val_inv_eq_inv_val] at h
  rw [slR', mul_sub, h, mul_smul_comm, mul_one, add_sub_cancel_left]

/-- Jimbo's R-matrix as a linear automorphism of the tensor square. -/
def crossing (q : Kˣ) (N : ℕ) :
    (Fin N → K) ⊗[K] (Fin N → K) ≃ₗ[K] (Fin N → K) ⊗[K] (Fin N → K) :=
  LinearEquiv.ofLinearMap (QuantumGroup.jimboRMatrix q N)
    (Matrix.toLin (pairBasis K N) (pairBasis K N) (slR' (q : K)))
    ((LinearMap.toMatrix (pairBasis K N) (pairBasis K N)).injective <| by
      rw [LinearMap.toMatrix_comp _ (pairBasis K N), toMatrix_jimboRMatrix,
        LinearMap.toMatrix_toLin, slR_mul_slR', LinearMap.toMatrix_id])
    ((LinearMap.toMatrix (pairBasis K N) (pairBasis K N)).injective <| by
      rw [LinearMap.toMatrix_comp _ (pairBasis K N), toMatrix_jimboRMatrix,
        LinearMap.toMatrix_toLin, mul_eq_one_comm.1 (slR_mul_slR' q N), LinearMap.toMatrix_id])

/-- The matrix of the inverse of Jimbo's R-matrix is `slR'`. -/
theorem toMatrix_crossing_symm (q : Kˣ) (N : ℕ) :
    LinearMap.toMatrix (pairBasis K N) (pairBasis K N) (crossing q N).symm.toLinearMap =
      slR' (q : K) :=
  LinearMap.toMatrix_toLin _ _ _

/-- A matrix whose columns are listed is the matrix with these columns. -/
theorem eq_colMatrix {n : ℕ} {M : Matrix (Fin n × Fin n) (Fin n × Fin n) (ZMod 101)}
    {g : ℕ → List (ℕ × ℕ)} (h : Col (pairMatrix M) g) : M = colMatrix n g := by
  ext x y
  have h := h (finProdFinEquiv x.swap) (finProdFinEquiv y.swap)
  rwa [pairMatrix, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Prod.swap_swap, Prod.swap_swap, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val] at h

attribute [local instance] prime_oneHundredOne

/-- The unit `2` modulo `101`. -/
def two : (ZMod 101)ˣ := Units.mk0 2 (by decide)

/-- **The columns of the R-matrix.** The sparse vectors `crossCol` are the columns of Jimbo's
R-matrix on the square of the vector representation of dimension `4`, for `q = 2` modulo `101`. -/
theorem toMatrix_jimboRMatrix_two :
    LinearMap.toMatrix (pairBasis (ZMod 101) 4) (pairBasis (ZMod 101) 4)
      (QuantumGroup.jimboRMatrix two 4) = colMatrix 4 crossCol :=
  (toMatrix_jimboRMatrix two 4).trans (eq_colMatrix col_slR)

/-- The sparse vectors `crossInvCol` are the columns of the inverse crossing. -/
theorem toMatrix_crossing_symm_two :
    LinearMap.toMatrix (pairBasis (ZMod 101) 4) (pairBasis (ZMod 101) 4)
      (crossing two 4).symm.toLinearMap = colMatrix 4 crossInvCol := by
  rw [toMatrix_crossing_symm, ← eq_colMatrix col_slR', two, Units.val_mk0]

/-- **The columns of the inverse R-matrix.** The sparse vectors `crossInvCol` are the columns of the
inverse of the matrix of Jimbo's R-matrix. -/
theorem inv_toMatrix_jimboRMatrix_two :
    (LinearMap.toMatrix (pairBasis (ZMod 101) 4) (pairBasis (ZMod 101) 4)
      (QuantumGroup.jimboRMatrix two 4))⁻¹ = colMatrix 4 crossInvCol := by
  rw [toMatrix_jimboRMatrix, ← eq_colMatrix col_slR']
  exact Matrix.inv_eq_right_inv (slR_mul_slR' two 4)

/-- **The columns of the operator of a letter.** Let `g` and `g'` list the columns of an R-matrix
`c` and of its inverse.  Then `letterCol` lists the columns of the operator by which the letter acts
in the braid group representation of `c`; the basis of the tensor power is numbered by the digits
of the labels. -/
theorem col_letterCol {n m : ℕ} [NeZero n]
    (c : (Fin n → ZMod 101) ⊗[ZMod 101] (Fin n → ZMod 101) ≃ₗ[ZMod 101]
      (Fin n → ZMod 101) ⊗[ZMod 101] (Fin n → ZMod 101)) {g g' : ℕ → List (ℕ × ℕ)}
    (hg : LinearMap.toMatrix (pairBasis (ZMod 101) n) (pairBasis (ZMod 101) n) c.toLinearMap =
      colMatrix n g)
    (hg' : LinearMap.toMatrix (pairBasis (ZMod 101) n) (pairBasis (ZMod 101) n)
      c.symm.toLinearMap = colMatrix n g')
    (hc : ∀ r ∈ (CoxeterMatrix.A (m - 1)).braidRelationsSet, QuantumGroup.braidWordHom c m r = 1)
    (x : Fin (m - 1) × Bool) :
    Col (codeMatrix n m (LinearMap.toMatrix (BraidAction.labelBasis (ZMod 101) (Fin n) m)
      (BraidAction.labelBasis (ZMod 101) (Fin n) m) (QuantumGroup.braidGroupRepresentation c m hc
        (bif x.2 then BraidGroup.sigma x.1 else (BraidGroup.sigma x.1)⁻¹)).toLinearMap))
      (letterCol n g g' x) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hx : LinearMap.toMatrix (BraidAction.labelBasis (ZMod 101) (Fin n) m)
      (BraidAction.labelBasis (ZMod 101) (Fin n) m) (QuantumGroup.braidGroupRepresentation c m hc
        (bif x.2 then BraidGroup.sigma x.1 else (BraidGroup.sigma x.1)⁻¹)).toLinearMap =
      YangBaxter.letterMatrix (colMatrix n g) (colMatrix n g') m x := by
    obtain ⟨i, e⟩ := x
    have key (c' : (Fin n → ZMod 101) ⊗[ZMod 101] (Fin n → ZMod 101) ≃ₗ[ZMod 101]
        (Fin n → ZMod 101) ⊗[ZMod 101] (Fin n → ZMod 101)) (M : Matrix _ _ (ZMod 101))
        (hM : LinearMap.toMatrix (pairBasis (ZMod 101) n) (pairBasis (ZMod 101) n)
          c'.toLinearMap = M) :
        LinearMap.toMatrix (BraidAction.labelBasis (ZMod 101) (Fin n) m)
          (BraidAction.labelBasis (ZMod 101) (Fin n) m)
          (QuantumGroup.braidGeneratorAction c' m i).toLinearMap =
        Matrix.of fun b a : Fin m → Fin n =>
          if ∀ j : Fin m, j.val ≠ i.val → j.val ≠ i.val + 1 → b j = a j then
            M (b (lo i), b (hi i)) (a (lo i), a (hi i)) else 0 := by
      rw [BraidAction.labelBasis, BraidAction.toMatrix_braidGeneratorAction, hM]
      ext b a
      refine if_congr (forall_congr' fun j => ?_) rfl rfl
      rw [← Fin.val_ne_iff, ← Fin.val_ne_iff]
      rfl
    cases e
    · rw [cond_false, map_inv, WordMatrix.braidGroupRepresentation_sigma,
        BraidAction.braidGeneratorAction_inv]
      exact key _ _ hg'
    · rw [cond_true, WordMatrix.braidGroupRepresentation_sigma]
      exact key _ _ hg
  rw [hx, codeMatrix_letterMatrix]
  refine Col.digitOp (pow_pos hn _) ?_
  cases x.2 <;> exact col_colMatrix _ _

end Published3.Links.SparseRMatrix
