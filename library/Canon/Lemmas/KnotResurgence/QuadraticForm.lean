/-
The quadratic form of a Neumann–Zagier datum with invertible `B`.
-/
import Canon.Lemmas.KnotResurgence.SymplecticProperty

/-!
# The quadratic form of a Neumann–Zagier datum

## Main results

* `ConjectureProofs.Resurgence.quadraticMatrix_transpose`: `B⁻¹ A` is symmetric.
* `ConjectureProofs.Resurgence.exists_rat_quadraticMatrix`: `B⁻¹ A` is rational.
-/

namespace ConjectureProofs.Resurgence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant of `B` in `ℂ`. -/
theorem det_map_cast_ne_zero {B : Matrix ι ι ℤ} (hB : B.det ≠ 0) :
    (B.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
  have h : (Int.castRingHom ℂ) B.det = (B.map (Int.cast : ℤ → ℂ)).det := RingHom.map_det _ _
  rw [← h]
  simpa using hB

/-- The quadratic form is symmetric. -/
theorem quadraticMatrix_transpose (D : NeumannZagierDatum ι) (hB : D.B.det ≠ 0) :
    D.quadraticMatrix.transpose = D.quadraticMatrix := by
  set Bc := D.B.map (Int.cast : ℤ → ℂ) with hBc
  set Ac := D.A.map (Int.cast : ℤ → ℂ) with hAc
  have h : Ac * Bc.transpose = Bc * Ac.transpose := by
    have h' := congrArg (Int.castRingHom ℂ).mapMatrix (NeumannZagierDatum.mul_transpose_eq D)
    simpa [map_mul, RingHom.mapMatrix_apply, hAc, hBc, Matrix.transpose_map] using h'
  have hu : IsUnit Bc.det := isUnit_iff_ne_zero.2 (det_map_cast_ne_zero hB)
  have hu' : IsUnit Bc.transpose.det := by rwa [Matrix.det_transpose]
  rw [NeumannZagierDatum.quadraticMatrix, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  calc Ac.transpose * Bc.transpose⁻¹
      = Bc⁻¹ * (Bc * Ac.transpose) * Bc.transpose⁻¹ := by
        rw [Matrix.nonsing_inv_mul_cancel_left _ _ hu]
    _ = Bc⁻¹ * Ac := by
        rw [← h, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hu']

/-- The inverse of an integer matrix has rational entries. -/
theorem exists_rat_inv_map (B : Matrix ι ι ℤ) (i j : ι) :
    ∃ q : ℚ, (B.map (Int.cast : ℤ → ℂ))⁻¹ i j = q := by
  refine ⟨((B.det : ℚ))⁻¹ * (B.adjugate i j : ℚ), ?_⟩
  have h1 : (B.map (Int.cast : ℤ → ℂ)).det = (B.det : ℂ) :=
    ((Int.castRingHom ℂ).map_det B).symm
  have h2 : (B.map (Int.cast : ℤ → ℂ)).adjugate = B.adjugate.map (Int.cast : ℤ → ℂ) :=
    ((Int.castRingHom ℂ).map_adjugate B).symm
  rw [Matrix.inv_def, h1, h2, Matrix.smul_apply, Ring.inverse_eq_inv', Matrix.map_apply]
  push_cast
  rfl

/-- The quadratic form is rational. -/
theorem exists_rat_quadraticMatrix (D : NeumannZagierDatum ι) :
    ∀ i j, ∃ q : ℚ, D.quadraticMatrix i j = q := fun i j => by
  choose q hq using exists_rat_inv_map D.B i
  refine ⟨∑ k, q k * D.A k j, ?_⟩
  rw [NeumannZagierDatum.quadraticMatrix, Matrix.mul_apply]
  push_cast
  exact Finset.sum_congr rfl fun k _ => by rw [hq, Matrix.map_apply]

end ConjectureProofs.Resurgence
