/-
The matrices of the fundamental solutions of the figure-eight knot.
-/
import Canon.Lemmas.FurtherTheorems.FundamentalMatrix.Basis
import Canon.Lemmas.FurtherTheorems.NeumannZagierIntegral.FigureEightMatrix

/-!
# The matrices of the fundamental solutions of the figure-eight knot

Garoufalidis, Gu and Mariño give a fundamental solution of the linear q-difference equation of the
figure-eight knot as matrices `Wₘ(q)`, and the Stokes matrices in terms of `W₋₁(q)`.

## Main results

* `FurtherTheorems.NeumannZagierIntegral.FigureEight.exists_isFundamentalMatrixPair`
* `FurtherTheorems.NeumannZagierIntegral.FigureEight.exists_stokesMatrices_eq`
-/

noncomputable section

open FurtherTheorems.StateIntegral.FigureEight hiding exists_isFundamentalPair

open scoped Matrix

namespace FurtherTheorems.NeumannZagierIntegral.FigureEight

variable {D : NeumannZagierDatum Bool}

/-- **The matrices `Wₘ(q)` of Garoufalidis, Gu and Mariño** for the figure-eight knot, for `|q| < 1`
and for `|q| > 1`, are the matrices of a pair of fundamental solutions. -/
theorem exists_isFundamentalMatrixPair (hD : HasMatrices D) :
    ∃ W W' : Fin 2 → (Bool → ℤ) → LaurentSeries ℂ, FactorizesThrough D W W' ∧
      ∀ m : ℤ, IsFundamentalMatrixPair D W W' ![pair m 0, pair (m + 1) 0] (fundamentalMatrix m)
        !![seriesZero (-m), -seriesOne (-m); seriesZero (-m - 1), -seriesOne (-m - 1)] := by
  obtain ⟨W, W', h, e⟩ := exists_fundamentalMatrix_eq hD
  exact ⟨W, W', h.2, fun m => ⟨h.1, Fintype.card_fin 2, ⟨isUnit_fundamentalMatrix m,
    isUnit_fundamentalMatrix_inv m⟩, _, _, e m⟩⟩

/-- The products of Garoufalidis, Gu and Mariño are determined by their constant terms. -/
theorem eq_of_det {s : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ)} (hdet : s.det = 2)
    (hs₀ : s.map PowerSeries.constantCoeff = !![0, -2; 1, 1]) :
    let κ (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ) :=
      M.map PowerSeries.C
    let ε (M : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ)) : Matrix (Fin 2) (Fin 2) ℂ :=
      M.map PowerSeries.constantCoeff
    let U := s * κ !![2, -1 / 2; -1, 1 / 2]
    let U' := κ !![-1, 1; 0, 1] * s * κ !![1 / 2, 1 / 2; 1 / 2, -1 / 2]
    let Y := κ (ε U)⁻¹ * U
    let Y' := κ (ε U')⁻¹ * U'
    let P := κ !![0, 1; 1, 1] * s * κ !![0, 1 / 2; 1 / 2, 0] * sᵀ * κ !![0, -1; 1, 2]
    let M := κ !![-1, -1; 0, 1] * s * κ !![0, 1 / 2; 1 / 2, 0] * sᵀ * κ !![1, 0; -2, 1]
    IsUnit U ∧ IsUnit U' ∧ P = Y' * κ (ε P) * Yᵀ ∧ M = Y'ᵀ⁻¹ * κ (ε M) * Y⁻¹ := by
  intro κ ε U U' Y Y' P M
  have hκ (M N : Matrix (Fin 2) (Fin 2) ℂ) : κ (M * N) = κ M * κ N := Matrix.map_mul
  have hε (M N : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ)) : ε (M * N) = ε M * ε N := Matrix.map_mul
  have hεκ (M : Matrix (Fin 2) (Fin 2) ℂ) : ε (κ M) = M := by
    ext i j
    simp [ε, κ]
  have hs₁ : ε s = !![0, -2; 1, 1] := hs₀
  have hU₀ : (ε U)⁻¹ = !![0, 1; -1, 2] := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hε, hεκ, hs₁]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hU₀' : (ε U')⁻¹ = !![0, 1; -1, 2] := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hε, hε, hεκ, hεκ, hs₁]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hT (M : Matrix (Fin 2) (Fin 2) ℂ) : (κ M)ᵀ = κ Mᵀ := rfl
  have hεT : ε sᵀ = !![0, 1; -2, 1] := by
    rw [show ε sᵀ = (ε s)ᵀ from rfl, hs₁]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hP : ε P = !![1, 3; 0, 1] := by
    simp only [P, hε, hεκ, hs₁, hεT]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hM : ε M = !![1, 0; -3, 1] := by
    simp only [M, hε, hεκ, hs₁, hεT]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hunit {M : Matrix (Fin 2) (Fin 2) ℂ} (h : M.det ≠ 0) : IsUnit (κ M) :=
    ((Matrix.isUnit_iff_isUnit_det M).2 h.isUnit).map PowerSeries.C.mapMatrix
  have hs : IsUnit s := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet, PowerSeries.isUnit_iff_constantCoeff, map_ofNat]
    exact (two_ne_zero' ℂ).isUnit
  have hU : IsUnit U := hs.mul (hunit (by norm_num [Matrix.det_fin_two]))
  have hU' : IsUnit U' := ((hunit (by norm_num [Matrix.det_fin_two])).mul hs).mul
    (hunit (by norm_num [Matrix.det_fin_two]))
  have hY : Y = κ !![0, 1; -1, 2] * U := congrArg (κ · * U) hU₀
  have hY' : Y' = κ !![0, 1; -1, 2] * U' := congrArg (κ · * U') hU₀'
  refine ⟨hU, hU', ?_, ?_⟩
  · have e₁ : !![0, 1; 1, 1] = (!![0, 1; -1, 2] * !![-1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    have e₂ : !![0, 1 / 2; 1 / 2, 0] = (!![1 / 2, 1 / 2; 1 / 2, -1 / 2] * !![1, 3; 0, 1] *
        !![2, -1 / 2; -1, 1 / 2]ᵀ : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    have e₃ : !![0, -1; 1, 2] = (!![0, 1; -1, 2]ᵀ : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hP, hY, hY']
    simp only [P, U, U', Matrix.transpose_mul, hT, e₁, e₂, e₃, hκ, Matrix.mul_assoc]
  · have hj (X : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ)) :
        sᵀ * (κ !![0, 1; -1, 0] * (s * X)) = κ !![0, 2; -2, 0] * X := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
      congr 1
      rw [Matrix.det_fin_two, ← map_ofNat (PowerSeries.C (R := ℂ))] at hdet
      ext1 i j
      fin_cases i <;> fin_cases j <;> simp [κ, Matrix.mul_apply, Fin.sum_univ_two]
      · ring
      · linear_combination hdet
      · linear_combination -hdet
      · ring
    have e₁ (X : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ)) : κ !![-1, 1; 0, 1]ᵀ *
        (κ !![0, 1; -1, 2]ᵀ * (κ !![-1, -1; 0, 1] * X)) = κ !![0, 1; -1, 0] * X := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hκ, ← hκ]
      congr 2
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    have e₂ (X : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ)) : κ !![1, 0; -2, 1] *
        (κ !![0, 1; -1, 2] * X) = κ !![0, 1; -1, 0] * X := by
      rw [← Matrix.mul_assoc, ← hκ]
      congr 2
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    have h : Y'ᵀ * M * Y = κ !![1, 0; -3, 1] := by
      simp only [hY, hY', M, U, U', Matrix.transpose_mul, hT, Matrix.mul_assoc, e₁, e₂, hj]
      simp only [← hκ]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    have hdY : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det _).1
      (hY ▸ (hunit (by norm_num [Matrix.det_fin_two])).mul hU)
    have hdY' : IsUnit Y'ᵀ.det := by
      rw [Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).1
        (hY' ▸ (hunit (by norm_num [Matrix.det_fin_two])).mul hU')
    rw [hM, ← h, Matrix.mul_assoc Y'ᵀ, Matrix.nonsing_inv_mul_cancel_left _ _ hdY',
      Matrix.mul_nonsing_inv_cancel_right _ _ hdY]

/-- **The Stokes matrices of the figure-eight knot**, as Garoufalidis, Gu and Mariño give them, are
determined by their constant terms and the matrices of a pair of fundamental solutions. -/
theorem exists_stokesMatrices_eq (hD : HasMatrices D) :
    let c (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ) :=
      M.map HahnSeries.C
    let p (M : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ)) : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ) :=
      M.map (HahnSeries.ofPowerSeries ℤ ℂ)
    let w : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ) := fundamentalMatrix (-1)
    ∃ (W W' : Fin 2 → (Bool → ℤ) → LaurentSeries ℂ)
      (U U' P M : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ)),
      let Y := (U.map PowerSeries.constantCoeff)⁻¹.map PowerSeries.C * U
      let Y' := (U'.map PowerSeries.constantCoeff)⁻¹.map PowerSeries.C * U'
      (FactorizesThrough D W W' ∧
        IsFundamentalMatrixPair D W W' ![pair (-1) 0, pair 0 0] (p U) (p U')) ∧
        (IsUnit U ∧ IsUnit U') ∧
        p P = c !![0, 1; 1, 1] * w * c !![0, 1 / 2; 1 / 2, 0] * wᵀ * c !![0, -1; 1, 2] ∧
        p M = c !![-1, -1; 0, 1] * w * c !![0, 1 / 2; 1 / 2, 0] * wᵀ * c !![1, 0; -2, 1] ∧
        P = Y' * (P.map PowerSeries.constantCoeff).map PowerSeries.C * Yᵀ ∧
        M = Y'ᵀ⁻¹ * (M.map PowerSeries.constantCoeff).map PowerSeries.C * Y⁻¹ := by
  intro c p w
  obtain ⟨W, W', hf, h⟩ := exists_isFundamentalMatrixPair hD
  obtain ⟨s, hs, hs₀⟩ := exists_map_eq_fundamentalMatrix
  obtain ⟨hU, hU', hP, hM⟩ := eq_of_det (det_eq_two hs) hs₀
  have hp (M N : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ)) : p (M * N) = p M * p N := Matrix.map_mul
  have hpC (M : Matrix (Fin 2) (Fin 2) ℂ) : p (M.map PowerSeries.C) = c M := by
    ext1 i j
    exact HahnSeries.ofPowerSeries_C _
  have hs₁ : p s = w := hs
  have hs₂ : p sᵀ = wᵀ := congrArg Matrix.transpose hs
  have hunit {M : Matrix (Fin 2) (Fin 2) ℂ} (h : M.det ≠ 0) : IsUnit M :=
    (Matrix.isUnit_iff_isUnit_det M).2 h.isUnit
  refine ⟨W, W', _, _, _, _, ⟨hf, ?_⟩, ⟨hU, hU'⟩, ?_, ?_, hP, hM⟩
  · have h' := h (-1)
    rw [neg_add_cancel] at h'
    refine (isFundamentalMatrixPair_iff_exists_mul h').2 ⟨!![2, -1 / 2; -1, 1 / 2],
      !![1 / 2, 1 / 2; -1 / 2, 1 / 2], ⟨hunit (by norm_num [Matrix.det_fin_two]),
        hunit (by norm_num [Matrix.det_fin_two])⟩, ?_, ?_⟩
    · rw [hp, hpC, hs₁]
    · rw [hp, hp, hpC, hpC, hs₁]
      have h₀ := seriesZero_recursion 0
      have h₁ := seriesOne_recursion 0
      rw [HahnSeries.single_zero_one, zero_add, zero_sub] at h₀ h₁
      have e₁ : c !![-1, 1; 0, 1] * w =
          !![seriesZero 1, seriesOne 1; seriesZero 0, seriesOne 0] := by
        ext1 i j
        fin_cases i <;> fin_cases j <;>
          simp [c, w, fundamentalMatrix, Matrix.mul_apply, Fin.sum_univ_two]
        · linear_combination -h₀
        · linear_combination -h₁
      have e₂ : !![seriesZero (- -1), -seriesOne (- -1); seriesZero (- -1 - 1),
          -seriesOne (- -1 - 1)] =
          !![seriesZero 1, seriesOne 1; seriesZero 0, seriesOne 0] * c !![1, 0; 0, -1] := by
        ext1 i j
        fin_cases i <;> fin_cases j <;> simp [c, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      have e₃ : !![1 / 2, 1 / 2; 1 / 2, -1 / 2] =
          (!![1, 0; 0, -1] * !![1 / 2, 1 / 2; -1 / 2, 1 / 2] : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      rw [e₁, e₂, e₃, Matrix.mul_assoc, ← Matrix.map_mul]
  · simp only [hp, hpC, hs₁, hs₂]
  · simp only [hp, hpC, hs₁, hs₂]

end FurtherTheorems.NeumannZagierIntegral.FigureEight

end
