import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Have
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The disc of a rectangle

An empty rectangle from the state `x` to the state `y` carries a Whitney disc from `x` to `y`: a
point `-ζ²` of the disc goes to the two points of the rectangle that correspond to `ζ` and `-ζ`
under an odd homeomorphism of the disc with the rectangle, and the other points of `x` stand
still.  Its multiplicity vanishes outside the rectangle and the corners of its domain are those
from `x` to `y`, so its domain is the chain of the rectangle (Manolescu, Ozsváth and Sarkar,
proof of Theorem 1.1).
-/

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Grid

open Set Metric

/-- The odd map of the plane that takes the unit disc onto the square `[-1, 1]²`. -/
def squareMap (z : ℂ) : ℝ × ℝ :=
  (‖z‖ / ‖((z.re, z.im) : ℝ × ℝ)‖) • (z.re, z.im)

/-- The map onto the square keeps the size, measured by the two norms. -/
theorem norm_squareMap (z : ℂ) : ‖squareMap z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [squareMap, hz]
  · have h : ‖((z.re, z.im) : ℝ × ℝ)‖ ≠ 0 := norm_ne_zero_iff.2 fun h =>
      hz (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rw [squareMap, norm_smul, norm_div, norm_norm, norm_norm, div_mul_cancel₀ _ h]

/-- The map onto the square is continuous. -/
theorem continuous_squareMap : Continuous squareMap := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z = 0
  · subst hz
    rw [ContinuousAt, show squareMap 0 = 0 by simp [squareMap], tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_squareMap]
    exact (continuous_norm.tendsto' _ _ norm_zero)
  · have h : ‖((z.re, z.im) : ℝ × ℝ)‖ ≠ 0 := norm_ne_zero_iff.2 fun h =>
      hz (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    have hc : ContinuousAt (fun z : ℂ => ((z.re, z.im) : ℝ × ℝ)) z := by fun_prop
    exact (continuous_norm.continuousAt.div hc.norm h).smul hc

/-- The map onto the square takes the disc into it. -/
theorem abs_squareMap_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    |(squareMap z).1| ≤ 1 ∧ |(squareMap z).2| ≤ 1 := by
  have h := (norm_squareMap z).trans_le hz
  rw [Prod.norm_def, max_le_iff] at h
  exact h

end FurtherProofs.DInvariant.FloerAnalysis.Grid
