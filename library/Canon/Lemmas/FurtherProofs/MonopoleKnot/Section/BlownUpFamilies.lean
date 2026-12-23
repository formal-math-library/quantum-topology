/-
Smooth families of pairs as families of points of the blow-up.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.FlowLines
import Canon.MonopoleFloer.Count

/-!
# Families of pairs on the blow-up

A smooth family of pairs whose spinors are not zero is a smooth family of points of the blow-up.

## Main result

* `FurtherProofs.MonopoleKnot.isSmoothPointFamily_blowUp`: the points over a family of pairs.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- **Smooth families of pairs** are smooth families of points of the blow-up. -/
theorem isSmoothPointFamily_blowUp {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {k : ℕ}
    {Z : (Fin k → ℝ) → MonopoleFloer.Field Y} (hZ : IsSmoothFamily Z) (hZ0 : ∀ w, (Z w).2 ≠ 0) :
    IsSmoothPointFamily fun w => blowUp e (Z w) := by
  have hs := isSmoothField_slice hZ
  have h1 : ContDiff ℝ ∞ fun w => ∫ y, ‖(Z w).2 y‖ ^ 2 ∂frameVolume e := by
    have hw : IsSmoothFamily fun w => ((0, (Z w).2) : MonopoleFloer.Field Y) :=
      ⟨contMDiff_const, hZ.2⟩
    simpa [fieldInner] using contDiff_fieldInner he hw hw
  have h2 : ContDiff ℝ ∞ fun w => (blowUp e (Z w)).radius := h1.sqrt fun w =>
    (integral_norm_sq_pos he (hs w).2.continuous (hZ0 w)).ne'
  exact ⟨⟨hZ.1, ((h2.inv fun w => (isConfiguration_blowUp he (hs w) (hZ0 w)).2.ne').contMDiff.comp
    contMDiff_fst).smul hZ.2⟩, h2⟩

end FurtherProofs.MonopoleKnot
