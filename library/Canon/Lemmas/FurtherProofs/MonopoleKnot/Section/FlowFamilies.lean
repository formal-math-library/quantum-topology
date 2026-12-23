/-
Smooth families of pairs on monopole trajectories.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.LinearFlow

/-!
# Families of pairs on flow lines

Near a regular flow line of monopoles the moduli space is a manifold.  Its charts give smooth families
of pairs at time zero, whose variations extend to decaying solutions of the linearised equation.

## Main definition

* `FurtherProofs.MonopoleKnot.IsFlowFamilyAt`: families of pairs which belong to the moduli space
  near a flow line.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y) {k : ℕ}

/-- The member `w` of a family of pairs is the pair of the path `z` at time zero, and the variations
of the family there extend to solutions of the linearised equation which decay modulo gauge between
`x` and `y`. -/
structure IsFlowFamilyAt (x y : MonopoleFloer.Field Y) (Z : (Fin k → ℝ) → MonopoleFloer.Field Y)
    (w : Fin k → ℝ) (z : ℝ → MonopoleFloer.Field Y) : Prop where
  apply_zero : z 0 = Z w
  exists_decaysBetween (v : Fin k → ℝ) : ∃ h, DecaysBetween he u x y h ∧ pairFlow he u q z h = 0 ∧
    h 0 = timeDeriv 1 (fun s : ℝ => Z (w + s • v)) 0

end FurtherProofs.MonopoleKnot
