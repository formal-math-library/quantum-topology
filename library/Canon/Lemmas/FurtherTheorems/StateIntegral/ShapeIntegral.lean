/-
The state integral as an integral over the logarithmic shapes.
-/
import Canon.FurtherTheorems.StateIntegral

/-!
# State integrals over the logarithmic shapes

The state integral of Dimofte and Garoufalidis is a number that does not depend on the shapes times
an integral over them.  This integral alone is easier to compute with.

* `FurtherTheorems.StateIntegral.HasShapeIntegral`: the value of the integral over the shapes.
-/

noncomputable section

open Complex MeasureTheory

namespace FurtherTheorems.StateIntegral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The logarithmic shapes on the lines at the angles `θ`. -/
def shapes (b : ℂ) (θ x : ι → ℝ) (j : ι) : ℂ :=
  I * (1 + b ^ 2) * θ j + b * x j

/-- The integrand as a function of the logarithmic shapes. -/
def integrand (D : NeumannZagierDatum ι) (b : ℂ) (l m : ι → ℤ) (Z : ι → ℂ) : ℂ :=
  gaussianFactor D b l m Z * ∏ j, tetrahedronDilog b (Z j)

/-- The integral over the logarithmic shapes, without factors that do not depend on them, converges
absolutely at some strict angle structures, and its value is `s` at all of these. -/
def HasShapeIntegral (D : NeumannZagierDatum ι) (b : ℂ) (l m : ι → ℤ) (s : ℂ) : Prop :=
  let f : (ι → ℝ) → (ι → ℝ) → ℂ := fun θ t => integrand D b l m (shapes b θ t)
  let Θ : Set (ι → ℝ) := {θ ∈ strictAngles D | Integrable (f θ)}
  0 < b.re ∧ D.B.det ≠ 0 ∧ Θ.Nonempty ∧ ∀ θ ∈ Θ, ∫ t, f θ t = s

end FurtherTheorems.StateIntegral

end
