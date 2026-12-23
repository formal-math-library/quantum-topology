/-
A connection on the plane that is not flat, and a contractible loop.
-/
import Canon.Lemmas.Gauge.Holonomy.CircleModel
import Canon.Lemmas.Gauge.VectorSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A connection on the plane with holonomy

The connection `(x / π) dy` with values in the line of `Gauge.HolonomyCircle.quarter` is not flat:
the unit circle bounds the area `π`, so `∫ (x / π) dy` around it is `1`.

## Main definitions

* `FurtherTheory.planeArea`: the connection.
* `FurtherTheory.planeLoop`: the unit circle as a loop.
-/

open Set
open scoped Manifold ContDiff Matrix.Norms.L2Operator Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory

open Gauge Gauge.HolonomyCircle

/-- The connection `(x / π) dy` with values in the line of `quarter`. -/
def planeArea : Connection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  Connection.ofContDiff
    (fun p : ℝ × ℝ => (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((p.1 / π) • quarter))
    (contDiff_const.smulRight (by fun_prop))
    fun p v => smul_mem_lieAlgebra (smul_mem_lieAlgebra quarter_mem (p.1 / π)) v.2

/-- The unit circle, as a loop at `(1, 0)`. -/
def planeLoop : Path ((1 : ℝ), (0 : ℝ)) (1, 0) where
  toFun s := (Real.cos (2 * π * s), Real.sin (2 * π * s))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The circle is smooth on `[0, 1]`. -/
theorem contMDiffOn_planeLoop :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ planeLoop.extend (Icc 0 1) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => (Real.cos (2 * π * t), Real.sin (2 * π * t)) := by fun_prop
  exact (contMDiff_iff_contDiff.2 h).contMDiffOn.congr fun t ht => planeLoop.extend_apply ht

end FurtherTheory
