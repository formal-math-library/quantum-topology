/-
The figure-eight knot as a two-bridge knot.
-/
import Canon.Bridge.Proofs.Knot.DoubleTwist
import Canon.Bridge.Proofs.Knot.TwoBridgeCover
import Canon.Bridge.Proofs.QHolonomic.TwoBridgeNames
import Canon.Knot.FigureEight
import Canon.Lemmas.Knot.TwistKnotPlats

/-!
# The figure-eight knot as a two-bridge knot

The figure-eight knot is the double twist knot of two bands of two half twists, hence a two-bridge
knot.

## Main results

* `FurtherProofs.exists_isTwoBridge_figureEight`
-/

namespace FurtherProofs

/-- The figure-eight knot is a two-bridge knot. -/
theorem exists_isTwoBridge_figureEight :
    ∃ (p : ℕ) (m : ℤ), Knot.IsTwoBridge p m Knot.figureEight.toSphere := by
  have h : Knot.IsDoubleTwist 2 (-2) Knot.figureEight.toSphere :=
    ⟨Knot.figureEightPlatOrientation,
      Knot.isDiagramOfSphere_twoBridge_figureEightCurve Knot.figureEight fun _ => rfl⟩
  obtain ⟨L, hKL, hL⟩ := h.exists_knot_isotopicB_toSphere
  obtain ⟨p, m, hodd, hp, -, hm⟩ := hL.exists_isTwoBridgeOfType (by norm_num) (by norm_num)
  obtain ⟨hc, K₀, hiso, h⟩ := Knot.isTwoBridge_toSphere_of_isTwoBridgeOfType hp hodd hm
  exact ⟨p, m, hc, K₀, hKL.trans hiso, h⟩

end FurtherProofs
