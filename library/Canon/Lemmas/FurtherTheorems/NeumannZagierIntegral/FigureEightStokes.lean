/-
The Stokes matrices of the figure-eight knot and the fundamental solutions of its q-difference
equations.
-/
import Canon.Lemmas.FurtherTheorems.NeumannZagierIntegral.FigureEightPair
import Canon.Lemmas.StatementNotions.StateIntegral.LaurentCoefficients
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Stokes matrices of the figure-eight knot

Garoufalidis, Gu and Mariño give the Stokes matrices of the figure-eight knot as products of
constant matrices and of matrices of values of two solutions of a q-difference equation.  These
products are determined by their constant terms.
-/

noncomputable section

open FurtherTheorems.StateIntegral.FigureEight hiding exists_isFundamentalPair

open scoped Matrix

namespace FurtherTheorems.NeumannZagierIntegral.FigureEight

variable {D : NeumannZagierDatum Bool}

/-- A Laurent series that converges for `0 < |q| < 1` is determined by its sum. -/
theorem eq_of_hasSum {x y : LaurentSeries ℂ} {f : ℂ → ℂ}
    (hx : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → HasSum (fun n : ℤ => x.coeff n * q ^ n) (f q))
    (hy : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → HasSum (fun n : ℤ => y.coeff n * q ^ n) (f q)) : x = y := by
  refine sub_eq_zero.1 (HahnSeries.ext
    (StatementNotions.StateIntegral.eq_zero_of_hasSum_laurent_zero (N := (x - y).order.natAbs)
      (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega)) fun q hq hq' => ?_))
  simpa only [sub_self, HahnSeries.coeff_sub, sub_mul] using (hx q hq hq').sub (hy q hq hq')

/-- The fundamental solutions for `|q| < 1` and for `|q| > 1` extend the series `G⁰` and `G¹`. -/
theorem exists_isFundamentalPair_series (hD : HasMatrices D) :
    ∃ W W' : Fin 2 → (Bool → ℤ) → LaurentSeries ℂ,
      (IsFundamentalPair D W W' ∧ FactorizesThrough D W W') ∧
      ∀ k i, W i (pair k 0) = ![seriesZero k, seriesOne k] i ∧
        W' i (pair (-k) 0) = ![seriesZero k, seriesOne k] i := by
  obtain ⟨W, W', h₁, h₂, hv⟩ := exists_isFundamentalPair hD
  refine ⟨W, W', ⟨h₁, h₂⟩, fun k => Fin.forall_fin_two.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · exact eq_of_hasSum (fun q hq hq' => (hv q hq hq' k 0).1) fun q => hasSum_seriesZero (m := k)
  · exact eq_of_hasSum (fun q hq hq' => (hv q hq hq' k 0).2) fun q => hasSum_seriesZero (m := k)
  · exact eq_of_hasSum (fun q hq hq' => (hv q hq hq' k 1).1) fun q => hasSum_seriesOne (m := k)
  · exact eq_of_hasSum (fun q hq hq' => (hv q hq hq' k 1).2) fun q => hasSum_seriesOne (m := k)

/-- **A product `X w C (Y w)ᵀ` is determined by its constant term**, for the matrix `w = W₋₁(q)` of
Garoufalidis, Gu and Mariño and constant matrices, if `X` and `Y` are invertible. -/
theorem exists_eq_iff {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsUnit X) (hY : IsUnit Y)
    (C₀ : Matrix (Fin 2) (Fin 2) ℂ) :
    let c (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ) :=
      M.map HahnSeries.C
    let F (C : Matrix (Fin 2) (Fin 2) ℂ) := c X * fundamentalMatrix (-1) * c C *
      (c Y * fundamentalMatrix (-1))ᵀ
    ∃ P₀ : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ), P₀.map (HahnSeries.ofPowerSeries ℤ ℂ) = F C₀ ∧
      ∀ P : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ), P = P₀ ↔
        (∃ C, P.map (HahnSeries.ofPowerSeries ℤ ℂ) = F C) ∧ P.map PowerSeries.constantCoeff =
          X * !![0, -2; 1, 1] * C₀ * (Y * !![0, -2; 1, 1])ᵀ := by
  intro c F
  obtain ⟨s, hs, hs₀⟩ := exists_map_eq_fundamentalMatrix
  set s₀ : Matrix (Fin 2) (Fin 2) ℂ := !![0, -2; 1, 1]
  have hs₀' : IsUnit s₀ := (Matrix.isUnit_iff_isUnit_det _).2 (by simp [s₀])
  let κ (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ) :=
    M.map PowerSeries.C
  have hκ (M : Matrix (Fin 2) (Fin 2) ℂ) : (κ M).map (HahnSeries.ofPowerSeries ℤ ℂ) = c M := by
    simp only [κ, c, Matrix.map_map, Function.comp_def, HahnSeries.ofPowerSeries_C]
  have hF (C : Matrix (Fin 2) (Fin 2) ℂ) :
      (κ X * s * κ C * (κ Y * s)ᵀ).map (HahnSeries.ofPowerSeries ℤ ℂ) = F C := by
    simp only [Matrix.map_mul, Matrix.transpose_map, hκ, hs, F]
  have hz (C : Matrix (Fin 2) (Fin 2) ℂ) :
      (κ X * s * κ C * (κ Y * s)ᵀ).map PowerSeries.constantCoeff = X * s₀ * C * (Y * s₀)ᵀ := by
    have h (M : Matrix (Fin 2) (Fin 2) ℂ) : (κ M).map PowerSeries.constantCoeff = M := by
      ext i j
      simp [κ]
    simp only [Matrix.map_mul, Matrix.transpose_map, h, hs₀]
  refine ⟨_, hF C₀, fun P => ⟨?_, ?_⟩⟩
  · rintro rfl
    exact ⟨⟨C₀, hF C₀⟩, hz C₀⟩
  · rintro ⟨⟨C, hC⟩, h⟩
    obtain rfl := Matrix.map_injective HahnSeries.ofPowerSeries_injective (hC.trans (hF C).symm)
    rw [hz] at h
    rw [(hX.mul hs₀').mul_left_cancel
      (((Matrix.isUnit_transpose _).2 (hY.mul hs₀')).mul_right_cancel h)]

/-- **The Stokes matrices of the figure-eight knot**, as Garoufalidis, Gu and Mariño give them, are
the only matrices of power series with the constant terms `(1 3; 0 1)` and `(1 0; -3 1)` that are
bilinear in the values of two fundamental solutions at `-1` and `0`, in the form given here. -/
theorem exists_stokesMatrices (hD : HasMatrices D) :
    let c (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ) :=
      M.map HahnSeries.C
    let p (M : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ)) : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ) :=
      M.map (HahnSeries.ofPowerSeries ℤ ℂ)
    let w : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ) := fundamentalMatrix (-1)
    ∃ (W W' : Fin 2 → (Bool → ℤ) → LaurentSeries ℂ) (A A' : Matrix (Fin 2) (Fin 2) ℂ)
      (Splus Sminus : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ)),
      let U : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ) := .of fun i j => W j (pair (![-1, 0] i) 0)
      let U' : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ) := .of fun i j => W' j (pair (![-1, 0] i) 0)
      (IsFundamentalPair D W W' ∧ FactorizesThrough D W W') ∧
        p Splus = c !![0, 1; 1, 1] * w * c !![0, 1 / 2; 1 / 2, 0] * wᵀ * c !![0, -1; 1, 2] ∧
        p Sminus = c !![-1, -1; 0, 1] * w * c !![0, 1 / 2; 1 / 2, 0] * wᵀ * c !![1, 0; -2, 1] ∧
        ∀ P M : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ), P = Splus ∧ M = Sminus ↔
          (∃ C C' : Matrix (Fin 2) (Fin 2) ℂ, p P = c A * U' * c C * (c A * U)ᵀ ∧
            p M = c A' * U * c C' * (c A' * U')ᵀ) ∧
            P.map PowerSeries.constantCoeff = !![1, 3; 0, 1] ∧
            M.map PowerSeries.constantCoeff = !![1, 0; -3, 1] := by
  intro c p w
  obtain ⟨W, W', h, hW⟩ := exists_isFundamentalPair_series hD
  have hU : (.of fun i j => W j (pair (![-1, 0] i) 0) : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ)) =
      w := by
    ext1 i j
    fin_cases i <;> fin_cases j <;> simp [w, fundamentalMatrix, (hW _ _).1]
  have hU' : (.of fun i j => W' j (pair (![-1, 0] i) 0) :
      Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ)) = c !![-1, 1; 0, 1] * w := by
    have h₀ := seriesZero_recursion 0
    have h₁ := seriesOne_recursion 0
    rw [HahnSeries.single_zero_one, zero_add, zero_sub] at h₀ h₁
    have e (i) := (hW 1 i).2
    have e' (i) := (hW 0 i).2
    rw [neg_zero] at e'
    ext1 i j
    fin_cases i <;> fin_cases j <;>
      simp [c, w, fundamentalMatrix, Matrix.mul_apply, Fin.sum_univ_two, e, e']
    · linear_combination h₀
    · linear_combination h₁
  have hc (M N : Matrix (Fin 2) (Fin 2) ℂ) : c M * (c N * w) = c (M * N) * w := by
    rw [← Matrix.mul_assoc, ← Matrix.map_mul]
  have hT (a b d e : ℂ) : (c !![a, b; d, e])ᵀ = c !![a, d; b, e] := by
    ext1 i j
    fin_cases i <;> fin_cases j <;> rfl
  have hX {M : Matrix (Fin 2) (Fin 2) ℂ} (h : M.det ≠ 0) : IsUnit M :=
    (Matrix.isUnit_iff_isUnit_det M).2 h.isUnit
  obtain ⟨Splus, hS, hS'⟩ := exists_eq_iff (X := !![0, 1; 1, 1]) (Y := !![0, 1; -1, 2])
    (hX (by simp)) (hX (by simp)) !![0, 1 / 2; 1 / 2, 0]
  obtain ⟨Sminus, hM, hM'⟩ := exists_eq_iff (X := !![-1, -1; 0, 1]) (Y := !![1, -2; 0, 1])
    (hX (by simp)) (hX (by simp)) !![0, 1 / 2; 1 / 2, 0]
  refine ⟨W, W', !![0, 1; -1, 2], !![-1, -1; 0, 1], Splus, Sminus, h, ?_, ?_, fun P M => ?_⟩
  · change _ = c _ * w * c _ * (c _ * w)ᵀ at hS
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, hT] at hS
    exact hS
  · change _ = c _ * w * c _ * (c _ * w)ᵀ at hM
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, hT] at hM
    exact hM
  · refine (and_congr (hS' P) (hM' M)).trans ?_
    have e1 : !![0, 1; 1, 1] * !![0, -2; 1, 1] * !![0, 1 / 2; 1 / 2, 0] *
        (!![0, 1; -1, 2] * !![0, -2; 1, 1])ᵀ = (!![1, 3; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    have e2 : !![-1, -1; 0, 1] * !![0, -2; 1, 1] * !![0, 1 / 2; 1 / 2, 0] *
        (!![1, -2; 0, 1] * !![0, -2; 1, 1])ᵀ = (!![1, 0; -3, 1] : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    have e3 : !![0, 1; -1, 2] * !![-1, 1; 0, 1] = (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    have e4 : !![-1, -1; 0, 1] * !![-1, 1; 0, 1] =
        (!![1, -2; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hU, hU', hc, hc, e1, e2, e3, e4]
    exact ⟨fun ⟨⟨⟨C, hC⟩, h⟩, ⟨C', hC'⟩, h'⟩ => ⟨⟨C, C', hC, hC'⟩, h, h'⟩,
      fun ⟨⟨C, C', hC, hC'⟩, h, h'⟩ => ⟨⟨⟨C, hC⟩, h⟩, ⟨C', hC'⟩, h'⟩⟩

end FurtherTheorems.NeumannZagierIntegral.FigureEight

end
