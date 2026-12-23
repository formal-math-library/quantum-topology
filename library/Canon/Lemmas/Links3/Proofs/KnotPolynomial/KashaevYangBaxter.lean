import Canon.Other.Proofs.Lemmas.KnotPolynomial.Kashaev.Equality
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.ColourMatrix

/-!
# The braid relation for Kashaev's R-matrix

The positive crossings of strands of one colour satisfy the braid relation as matrices of Laurent
polynomials. At a root of unity they are conjugate to Kashaev's R-matrix, up to a scalar, so that
matrix is invertible and satisfies the braid relation.

## Main results

* `Published3.Links.KashaevYangBaxter.colourOp_braid`: the relation in a variable colour.
* `Published3.Links.KashaevYangBaxter.isUnit_det_rMatrix`: Kashaev's R-matrix is invertible.
* `Published3.Links.KashaevYangBaxter.localMatrix_rMatrix_braid`: the relation for this matrix.
-/

noncomputable section

open Canon Canon.TorusKnotJones Canon.Kashaev Finset Matrix
open scoped Kronecker LaurentPolynomial

namespace Published3.Links.KashaevYangBaxter

open QHolonomicity QHolonomicity.WeightModule MelvinMorton

/-- Matrices that a base change takes to multiples of others have products of three letters that
it takes to multiples of the products of the others. -/
theorem mul_mul_mul_eq_smul {m K : Type*} [Fintype m] [CommRing K] {X Y D C E : Matrix m m K}
    {c : K} (hX : X * D = c • (D * C)) (hY : Y * D = c • (D * E)) :
    X * Y * X * D = (c * c * c) • (D * (C * E * C)) := by
  rw [Matrix.mul_assoc, hX, Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc Y, hY,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc D, ← Matrix.mul_assoc X, hX,
    Matrix.smul_mul, smul_smul, smul_smul, Matrix.mul_assoc D, Matrix.mul_assoc]

/-- The positive crossings of strands of one colour satisfy the braid relation over a field in
which the parameter has infinite order. -/
theorem colourOp_braid_field {K : Type*} [Field K] {A : Kˣ} (hA : ∀ k : ℤ, A ^ k = 1 → k = 0)
    (N : ℕ) {n i : ℕ} (h : i + 1 < n) :
    colourOp A N n i * colourOp A N n (i + 1) * colourOp A N n i =
      colourOp A N n (i + 1) * colourOp A N n i * colourOp A N n (i + 1) := by
  have hi := crossingOp_mul_gauge N n hA i (by omega)
  have hj := crossingOp_mul_gauge N n hA (i + 1) h
  have key := (mul_mul_mul_eq_smul hi hj).symm.trans ((congrArg (· * _)
    (crossingOp_braid (forall_pow_ne_one hA) i h)).trans (mul_mul_mul_eq_smul hj hi))
  ext s t
  have hst := congrFun (congrFun (smul_right_injective _ (mul_ne_zero
    (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) (Units.ne_zero _)) key) s) t
  rw [diagonal_mul, diagonal_mul] at hst
  exact mul_left_cancel₀ (prod_ne_zero_iff.2 fun j _ => gauge_ne_zero hA N _) hst

/-- **The braid relation** for the positive crossings of strands of one colour, over any ring. -/
theorem colourOp_braid {R : Type*} [CommRing R] (a : Rˣ) (N : ℕ) {n i : ℕ} (h : i + 1 < n) :
    colourOp a N n i * colourOp a N n (i + 1) * colourOp a N n i =
      colourOp a N n (i + 1) * colourOp a N n i * colourOp a N n (i + 1) := by
  have h0 : colourOp laurentVariable N n i * colourOp laurentVariable N n (i + 1) *
        colourOp laurentVariable N n i =
      colourOp laurentVariable N n (i + 1) * colourOp laurentVariable N n i *
        colourOp laurentVariable N n (i + 1) := by
    refine Matrix.map_injective intLaurentToRatFunc_injective ?_
    have hu : Units.map intLaurentToRatFunc.toMonoidHom laurentVariable =
        QHolonomicity.bracketUnit := map_laurentVariable
    change intLaurentToRatFunc.mapMatrix _ = intLaurentToRatFunc.mapMatrix _
    simp only [map_mul, colourOp_map, hu]
    exact colourOp_braid_field bracketUnit_zpow_inj N h
  let φ : ℤ[T;T⁻¹] →+* R := LaurentPolynomial.eval₂ (Int.castRingHom R) a
  have hφ : Units.map φ.toMonoidHom laurentVariable = a :=
    Units.ext (by simp [φ, laurentVariable])
  have := congrArg φ.mapMatrix h0
  simpa only [map_mul, colourOp_map, hφ] using this

variable {N : ℕ}

/-- A positive crossing in the labels of the two parts of the library. -/
theorem localMatrix_colourMatrix {n : ℕ} (i : Fin n) :
    localMatrix (colourMatrix N true) i =
      (colourOp (quarterRoot N) N n i)ᵀ.submatrix (fun s j => (s j).rev) fun s j => (s j).rev := by
  ext s t
  simp only [localMatrix, colourMatrix, colourOp, of_apply, submatrix_apply, transpose_apply,
    dif_pos i.isLt, Fin.rev_rev, if_true, Fin.eta]
  refine if_congr (forall_congr' fun j => ?_) rfl rfl
  rw [Fin.rev_inj, eq_comm]

/-- The positive crossings of strands of one colour satisfy the braid relation at the root of
unity. -/
theorem localMatrix_colourMatrix_braid {n : ℕ} {i j : Fin n} (h : (i : ℕ) + 1 = j) :
    localMatrix (colourMatrix N true) i * localMatrix (colourMatrix N true) j *
        localMatrix (colourMatrix N true) i =
      localMatrix (colourMatrix N true) j * localMatrix (colourMatrix N true) i *
        localMatrix (colourMatrix N true) j := by
  have hrev : Function.Bijective fun (s : Fin (n + 1) → Fin N) j => (s j).rev :=
    Function.Involutive.bijective fun s => funext fun j => Fin.rev_rev _
  simp only [localMatrix_colourMatrix, ← submatrix_mul _ _ _ _ _ hrev, ← transpose_mul,
    ← mul_assoc]
  rw [← h, colourOp_braid (quarterRoot N) N (by omega)]

variable [NeZero N]

/-- Kashaev's R-matrix at two neighbouring places is conjugate to a positive crossing of strands
of one colour, up to a scalar. -/
theorem localMatrix_rMatrix_mul_wordBase {n : ℕ} (i : Fin n) :
    localMatrix (rMatrix N) i * wordBase N n =
      (-root N) • (wordBase N n * localMatrix (colourMatrix N true) i) :=
  localMatrix_mul_siteMatrix _ i (by
    simpa only [Fin.val_castSucc, Fin.val_succ, if_true, zpow_one] using
      ite_rMatrix_mul_siteBase true (i : ℕ))

/-- The base change of all places is invertible. -/
theorem wordBase_mul (n : ℕ) : wordBase N n * siteMatrix (fun p => siteBaseInv N p) = 1 :=
  mul_eq_one_comm.1 (by simp only [wordBase, siteMatrix_mul, siteBaseInv_mul, siteMatrix_one])

/-- **The braid relation** for Kashaev's R-matrix. -/
theorem localMatrix_rMatrix_braid {n : ℕ} {i j : Fin n} (h : (i : ℕ) + 1 = j) :
    localMatrix (rMatrix N) i * localMatrix (rMatrix N) j * localMatrix (rMatrix N) i =
      localMatrix (rMatrix N) j * localMatrix (rMatrix N) i * localMatrix (rMatrix N) j := by
  have hi := localMatrix_rMatrix_mul_wordBase (N := N) i
  have hj := localMatrix_rMatrix_mul_wordBase (N := N) j
  have key := (mul_mul_mul_eq_smul hi hj).trans ((congrArg (fun C => _ • (_ * C))
    (localMatrix_colourMatrix_braid h)).trans (mul_mul_mul_eq_smul hj hi).symm)
  have hcancel : ∀ M : Matrix (Fin (n + 1) → Fin N) (Fin (n + 1) → Fin N) ℂ,
      M * wordBase N n * siteMatrix (fun p => siteBaseInv N p) = M := fun M => by
    rw [Matrix.mul_assoc, wordBase_mul, Matrix.mul_one]
  exact (hcancel _).symm.trans ((congrArg (· * _) key).trans (hcancel _))

/-- **Kashaev's R-matrix is invertible.** -/
theorem isUnit_det_rMatrix : IsUnit (rMatrix N).det := by
  have hB : siteBase N 0 ⊗ₖ siteBase N 1 * siteBaseInv N 0 ⊗ₖ siteBaseInv N 1 = 1 := by
    rw [← mul_kronecker_mul, mul_eq_one_comm.1 (siteBaseInv_mul 0),
      mul_eq_one_comm.1 (siteBaseInv_mul 1), one_kronecker_one]
  have h : rMatrix N * siteBase N 0 ⊗ₖ siteBase N 1 =
      (-root N) • (siteBase N 0 ⊗ₖ siteBase N 1 * colourMatrix N true) := by
    have := ite_rMatrix_mul_siteBase (N := N) true 0
    rwa [if_pos rfl, if_pos rfl, zpow_one] at this
  have hroot : -root N ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  refine isUnit_det_of_right_inverse (B := (-root N)⁻¹ • (siteBase N 0 ⊗ₖ siteBase N 1 *
    colourMatrix N false * siteBaseInv N 0 ⊗ₖ siteBaseInv N 1)) ?_
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.smul_mul,
    smul_smul, inv_mul_cancel₀ hroot, one_smul, Matrix.mul_assoc (_ ⊗ₖ _),
    colourMatrix_mul_colourMatrix, Matrix.mul_one, hB]

end Published3.Links.KashaevYangBaxter

end
