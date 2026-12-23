import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The model of a blown-up field

Four-space has coordinates `(z, w)` and the height is the real part of `w`.  The two maps
`(u, z) ↦ (z, u z)` and `(s, w) ↦ (s w, w)` are the charts of its blowing up at the origin.  The
field `(B z w̄, A)`, with `A` real and positive, is vertical off a small ball and lifts smoothly
to both charts; near the origin of the first it is the linear field `(z̄, ū)`, with a saddle of
index two, and the second has no critical point of the height.  The field commutes with the
rotations of `z` and keeps the imaginary part of `w`.

## Main definitions

* `FurtherProofs.DInvariant.HandleCalculus.Wall.BlowUp.collapseA`, `collapseB`: the two charts.
-/

open Set Function Filter Topology Real Complex

open scoped ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.HandleCalculus.Wall.BlowUp

/-- Four-space in two complex coordinates. -/
@[reducible] def C2 : Type := ℂ × ℂ

/-- The chart `(s, w) ↦ (s w, w)`. -/
def collapseA (p : C2) : C2 := (p.1 * p.2, p.2)

/-- The chart `(u, z) ↦ (z, u z)`. -/
def collapseB (p : C2) : C2 := (p.2, p.1 * p.2)

/-- The squared length. -/
def rad (q : C2) : ℝ := normSq q.1 + normSq q.2

/-- The squared modulus is smooth. -/
theorem contDiff_normSq : ContDiff ℝ ∞ (normSq : ℂ → ℝ) := by
  rw [show (normSq : ℂ → ℝ) = fun z => ‖z‖ ^ 2 from funext Complex.normSq_eq_norm_sq]
  exact contDiff_norm_sq ℝ

/-- The squared radius of a point of the chart `(u, z)`. -/
theorem rad_collapseB (p : C2) : rad (collapseB p) = normSq p.2 * (1 + normSq p.1) := by
  simp only [rad, collapseB, map_mul]
  ring

/-- The squared radius of a point of the chart `(s, w)`. -/
theorem rad_collapseA (p : C2) : rad (collapseA p) = normSq p.2 * (1 + normSq p.1) := by
  simp only [rad, collapseA, map_mul]
  ring

/-- The differential of the first chart. -/
theorem fderiv_collapseB (p v : C2) :
    fderiv ℝ collapseB p v = (v.2, p.1 * v.2 + p.2 * v.1) := by
  have h : HasFDerivAt collapseB _ p := (hasFDerivAt_snd (𝕜 := ℝ)).prodMk
    ((hasFDerivAt_fst (𝕜 := ℝ)).mul' (hasFDerivAt_snd (𝕜 := ℝ)))
  rw [h.fderiv]
  simp [mul_comm]

/-- The differential of the second chart. -/
theorem fderiv_collapseA (p v : C2) :
    fderiv ℝ collapseA p v = (p.1 * v.2 + p.2 * v.1, v.2) := by
  have h : HasFDerivAt collapseA _ p := ((hasFDerivAt_fst (𝕜 := ℝ)).mul'
    (hasFDerivAt_snd (𝕜 := ℝ))).prodMk (hasFDerivAt_snd (𝕜 := ℝ))
  rw [h.fderiv]
  simp [mul_comm]

end FurtherProofs.DInvariant.HandleCalculus.Wall.BlowUp

end
