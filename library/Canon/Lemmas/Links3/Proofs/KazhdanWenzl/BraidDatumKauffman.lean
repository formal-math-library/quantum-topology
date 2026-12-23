import Canon.Lemmas.KazhdanWenzl.BCD.MatrixModel.BraidDatum
import Canon.Lemmas.Links3.Kauffman.Coordinates

/-!
# Braiding data on words as Kauffman braidings

A braiding datum on words in the letters `ι`, `KazhdanWenzl.BraidDatum`, lists the coefficients of a
crossing, a cup and a cap on the space `V = ι → k` with their relations. These tensors are a
Kauffman braiding on `V` in the official sense, `Published3.KauffmanBraiding`, with the same
parameters `q` and `r`.

## Main definitions

* `Published3.Links.BraidDatum.toKauffman`: the Kauffman braiding of a braiding datum, with the
  coefficients of its crossing, cup and cap in `toKauffman_crossing`, `toKauffman_cup` and
  `toKauffman_cap`.
* `Published3.Links.BraidDatum.pairMatrix`: the matrix of an array of degrees two and two.

## Main results

* `Published3.Links.BraidDatum.toKauffman_cap_cup`: the value of a circle.
* `Published3.Links.BraidDatum.squareOp_cupCap`: the cap followed by the cup.
-/

noncomputable section

open KazhdanWenzl KazhdanWenzl.WordArray
open scoped TensorProduct

namespace Published3.Links.BraidDatum

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

/-- A composite of arrays as a sum over the labels of the strands in the middle. -/
theorem comp_apply_ofFn (n : ℕ) (f g : Arr k ι) (K L : List ι) :
    comp n f g K L = ∑ J : Fin n → ι, f K (List.ofFn J) * g (List.ofFn J) L := by
  rw [comp_apply, words, Finset.sum_image List.ofFn_injective.injOn]

/-- The matrix on pairs of labels of an array of degrees two and two. -/
def pairMatrix (f : Arr k ι) : Matrix (ι × ι) (ι × ι) k :=
  Matrix.of fun x y => f [y.1, y.2] [x.1, x.2]

/-- A composite of arrays through two strands. -/
theorem comp_two_apply (f g : Arr k ι) (K L : List ι) :
    comp 2 f g K L = ∑ x : ι × ι, f K [x.1, x.2] * g [x.1, x.2] L := by
  rw [comp_apply_ofFn, ← (finTwoArrowEquiv ι).symm.sum_comp]
  simp

/-- Three labels as a function. -/
private def tripleEquiv : (ι × ι) × ι ≃ (Fin 3 → ι) where
  toFun x := ![x.1.1, x.1.2, x.2]
  invFun f := ((f 0, f 1), f 2)
  left_inv _ := rfl
  right_inv f := by
    ext i
    fin_cases i <;> rfl

/-- A composite of arrays through three strands. -/
theorem comp_three_apply (f g : Arr k ι) (K L : List ι) :
    comp 3 f g K L = ∑ x : (ι × ι) × ι, f K [x.1.1, x.1.2, x.2] * g [x.1.1, x.1.2, x.2] L := by
  rw [comp_apply_ofFn, ← tripleEquiv.sum_comp]
  rfl

/-- The matrix on triples of labels of an array of degrees three and three. -/
private def tripleMatrix (f : Arr k ι) : Matrix ((ι × ι) × ι) ((ι × ι) × ι) k :=
  Matrix.of fun x y => f [y.1.1, y.1.2, y.2] [x.1.1, x.1.2, x.2]

/-- Composites of arrays are products of matrices in the opposite order. -/
theorem pairMatrix_comp (f g : Arr k ι) :
    pairMatrix (comp 2 f g) = pairMatrix g * pairMatrix f := by
  ext x y
  simp [pairMatrix, comp_two_apply, Matrix.mul_apply, mul_comm]

private theorem tripleMatrix_comp (f g : Arr k ι) :
    tripleMatrix (comp 3 f g) = tripleMatrix g * tripleMatrix f := by
  ext x y
  simp [tripleMatrix, comp_three_apply, Matrix.mul_apply, mul_comm]

omit [Fintype ι] in
private theorem tripleMatrix_padR (f : Arr k ι) :
    tripleMatrix (padR 2 2 f 1) = onFirstTwo (pairMatrix f) := by
  ext x y
  simp [tripleMatrix, padR, kron_apply, one_apply, onFirstTwo_apply, pairMatrix, eq_comm]

omit [Fintype ι] in
private theorem tripleMatrix_padL (f : Arr k ι) :
    tripleMatrix (padL 1 f) = onLastTwo (pairMatrix f) := by
  ext x y
  simp [tripleMatrix, padL, kron_apply, one_apply, onLastTwo_apply, pairMatrix, eq_comm]

omit [Fintype ι] in
/-- The matrix of the identity. -/
theorem pairMatrix_one : pairMatrix (one k ι 2) = 1 := by
  ext x y
  simp [pairMatrix, one_apply, Matrix.one_apply, Prod.ext_iff, eq_comm]

variable {P : TubaWenzl.Param k} (B : BraidDatum P ι)

/-- The matrix of the cap followed by the cup. -/
theorem pairMatrix_cupCap : pairMatrix B.cupCap =
    Matrix.vecMulVec (fun x => B.C [] [x.1, x.2]) fun x => B.D [x.1, x.2] [] := by
  ext x y
  simp [pairMatrix, BraidDatum.cupCap, comp_apply, words_zero, Matrix.vecMulVec_apply, mul_comm]

/-- The matrices of the crossing, the cup and the cap of a braiding datum. -/
def toMatrices : KauffmanMatrices ((P.q : k) - (P.q : k)⁻¹) P.r ι where
  crossing :=
    { val := pairMatrix B.X
      inv := pairMatrix B.Xinv
      val_inv := by rw [← pairMatrix_comp, B.Xinv_X, pairMatrix_one]
      inv_val := by rw [← pairMatrix_comp, B.X_Xinv, pairMatrix_one] }
  cup x := B.C [] [x.1, x.2]
  cap x := B.D [x.1, x.2] []
  zigzag a c := by
    have h := congrFun (congrFun B.snake₁ [a]) [c]
    simpa [comp_three_apply, padL, padR, kron_apply, one_apply, Fintype.sum_prod_type, mul_comm]
      using h
  skein := by
    have h : pairMatrix B.X - pairMatrix B.Xinv =
        P.eta • (pairMatrix (one k ι 2) - pairMatrix B.cupCap) :=
      Matrix.ext fun x y => congrFun (congrFun B.skein [y.1, y.2]) [x.1, x.2]
    rw [pairMatrix_one, pairMatrix_cupCap] at h
    exact h
  kink := by
    ext x
    have h := congrFun (congrFun B.twist_C []) [x.1, x.2]
    simpa [comp_two_apply, Matrix.mulVec, dotProduct, pairMatrix, mul_comm] using h
  slide a b c d := by
    have h : comp 3 (padL 1 B.Xinv) (padR 2 0 B.D 1) = comp 3 (padR 2 2 B.X 1) (padL 1 B.D) := by
      rw [← B.slideD₂, comp_assoc 3 3 (padL 1 B.X), ← comp_assoc 3 3 (padL 1 B.Xinv),
        BraidDatum.comp_right, B.Xinv_X, padL_one,
        one_comp (comp_mem (padR_mem B.X_mem 1) (padL_mem 1 B.D_mem))]
    have h' := congrFun (congrFun h [a, b, c]) [d]
    simpa [comp_three_apply, padL, padR, kron_apply, one_apply, Fintype.sum_prod_type, mul_comm,
      pairMatrix] using h'
  braid := by
    have h := congrArg tripleMatrix B.braid
    simpa only [tripleMatrix_comp, tripleMatrix_padR, tripleMatrix_padL, Matrix.mul_assoc] using h

/-- The Kauffman braiding of a braiding datum. -/
def toKauffman : KauffmanBraiding k (ι → k) P.q P.r :=
  (toMatrices B).toBraiding (Pi.basisFun k ι) rfl

/-- The crossing of the Kauffman braiding has the coefficients of the crossing of the datum. -/
theorem toKauffman_crossing (u v : ι) :
    (toKauffman B).crossing (Pi.single u 1 ⊗ₜ Pi.single v 1) =
      ∑ x, ∑ y, B.X [u, v] [x, y] • (Pi.single x 1 ⊗ₜ[k] Pi.single y 1) := by
  have h := squareOp_tmul (Pi.basisFun k ι) (pairMatrix B.X) u v
  simp only [Pi.basisFun_apply, cupOf] at h
  exact h

/-- The cup of the Kauffman braiding has the coefficients of the cup of the datum. -/
theorem toKauffman_cup :
    (toKauffman B).cup = ∑ x, ∑ y, B.C [] [x, y] • (Pi.single x 1 ⊗ₜ[k] Pi.single y 1) := by
  simp only [← Pi.basisFun_apply]
  rfl

/-- The cap of the Kauffman braiding has the coefficients of the cap of the datum. -/
theorem toKauffman_cap (x y : ι) :
    (toKauffman B).cap (Pi.single x 1 ⊗ₜ Pi.single y 1) = B.D [x, y] [] := by
  have h := capOf_tmul (Pi.basisFun k ι) (fun i j => B.D [i, j] []) x y
  simp only [Pi.basisFun_apply] at h
  exact h

/-- The value of a circle. -/
theorem toKauffman_cap_cup : (toKauffman B).cap (toKauffman B).cup = P.d := by
  have h := congrFun (congrFun B.loop []) []
  simpa [toKauffman_cup, toKauffman_cap, comp_two_apply, one_apply, Fintype.sum_prod_type] using h

/-- The cap followed by the cup. -/
theorem squareOp_cupCap : squareOp (Pi.basisFun k ι) (pairMatrix B.cupCap) =
    (toKauffman B).cap.smulRight (toKauffman B).cup := by
  rw [pairMatrix_cupCap]
  exact LinearMap.ext fun x => squareOp_vecMulVec (Pi.basisFun k ι) _ _ x

end Published3.Links.BraidDatum
