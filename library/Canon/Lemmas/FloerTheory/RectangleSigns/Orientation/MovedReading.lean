/-
The reading of a rectangle at its own height.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Readings
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandSections

/-!
# The moved reading

The band move carries a reading of a rectangle to a reading at the height of the rectangle, with
no translation, in the moved chart family.

## Main results

* `FloerTheory.RectangleSigns.IsRectangleReading.moved`: **the moved reading**.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {J : RectangleFields S d}
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {h : ℝ} {hh : 1 / 5 ≤ h}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {δ : ℝ} {ξ : RectangleW d hh}

/-- **The moved reading.** -/
theorem IsRectangleReading.moved (hr : IsRectangleReading a b c e J q hh Φ Ψ δ ξ)
    (hδ : |δ| < bandRadius h) (hH : 1 / 5 ≤ h + δ) :
    IsRectangleReading a b c e J q hH (moveChart (bandBack h δ) Φ) (moveChart (bandBack h δ) Ψ) 0
      ((moveSections (isHeightMove_band hh hδ) hh hH).symm ξ) := by
  obtain ⟨x, y, z, v, V, W, ρ, R, hsm, hc, hq, -, hs, -⟩ := hr
  obtain ⟨R', hc'⟩ := (isHeightMove_bandBack hh hδ).exists_isRectangleChart (by linarith) hc
  have hsec : IsRectangleSection (h + δ) (moveChart (bandBack h δ) Φ) ρ
      (Punctured.rep ((moveSections (isHeightMove_band hh hδ) hh hH).symm ξ)) q.2 := by
    rw [rep_moveSections_symm]
    exact isRectangleSection_moveChart hh hδ hs
  have hband := isBandSection_zero.2 hsec
  have hh' := hsm.2.2
  rw [hq] at hh'
  refine ⟨x, y, z, v, _, _, ρ, R', hsm, hc', by rw [hq, add_zero],
    by rw [abs_zero]; exact bandRadius_pos (by linarith), hband, ?_⟩
  exact hc'.rectangleEquation_eq_zero (δ := 0) (c := (0 : EuclideanSpace ℝ (Fin 0)))
    (J := fun _ => J) (by simpa only [add_zero] using hh') hband

end FloerTheory.RectangleSigns

end
