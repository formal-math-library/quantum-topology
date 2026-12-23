/-
The matrices of the fundamental solutions of the figure-eight knot in terms of its state integral.
-/
import Canon.Lemmas.FurtherTheorems.NeumannZagierIntegral.FigureEightStokes
import Canon.Lemmas.FurtherTheorems.StateIntegral.FundamentalMatrix

/-!
# The matrices of the figure-eight knot and the state integral

The matrices `Wₘ(q)` and `Wₘ(q⁻¹)` of Garoufalidis, Gu and Mariño consist of values of two fundamental
solutions of the q-difference equations of the state integral of the figure-eight knot.

## Main results

* `FurtherTheorems.NeumannZagierIntegral.FigureEight.exists_fundamentalMatrix_eq`
-/

noncomputable section

open FurtherTheorems.StateIntegral.FigureEight hiding exists_isFundamentalPair

namespace FurtherTheorems.NeumannZagierIntegral.FigureEight

/-- **The matrices `Wₘ(q)` and `Wₘ(q⁻¹)`** are values of fundamental solutions at `m` and `m + 1`, up
to the sign of the second solution for `|q| > 1`. -/
theorem exists_fundamentalMatrix_eq {D : NeumannZagierDatum Bool} (hD : HasMatrices D) :
    ∃ W W' : Fin 2 → (Bool → ℤ) → LaurentSeries ℂ,
      (IsFundamentalPair D W W' ∧ FactorizesThrough D W W') ∧
      ∀ m : ℤ, fundamentalMatrix m =
          Matrix.of (fun i j => W j (![pair m 0, pair (m + 1) 0] i)) *
            (1 : Matrix (Fin 2) (Fin 2) ℂ).map HahnSeries.C ∧
        !![seriesZero (-m), -seriesOne (-m); seriesZero (-m - 1), -seriesOne (-m - 1)] =
          Matrix.of (fun i j => W' j (![pair m 0, pair (m + 1) 0] i)) *
            (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ).map HahnSeries.C := by
  obtain ⟨W, W', h, hW⟩ := exists_isFundamentalPair_series hD
  refine ⟨W, W', h, fun m => ⟨?_, ?_⟩⟩
  · ext1 i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, fundamentalMatrix, (hW _ _).1]
  · have h (k : ℤ) (i : Fin 2) : W' i (pair k 0) = ![seriesZero (-k), seriesOne (-k)] i := by
      simpa using (hW (-k) i).2
    ext1 i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, h] <;> ring_nf

end FurtherTheorems.NeumannZagierIntegral.FigureEight

end
