/-
Velocities of curves of representations of the integers in the real units.
-/
import Canon.Goldman.RepresentationSpace
import Canon.Lemmas.Goldman.LieGroup.UnitsCurve
import Canon.Lemmas.Goldman.Representation.RealLine
import Canon.Lemmas.Goldman.Representation.SmoothCurve
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Curves of representations of `ℤ` in `ℝˣ`

## Main results

* `Goldman.RealLine.trivialCoeff`, `Goldman.RealLine.genValue`: the coefficients at the trivial
  representation and the value at the generator.
* `Goldman.RealLine.hasDerivAt_value`: the derivative of a value along a curve.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Goldman.RealLine

/-- The coefficients at the trivial representation of `ℤ`. -/
abbrev trivialCoeff : Rep ℝ (Multiplicative ℤ) :=
  Rep.of (k := ℝ) (G := Multiplicative ℤ)
    (MonoidHom.comp (LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ) (1 : Multiplicative ℤ →* ℝˣ))

/-- The value at the generator. -/
abbrev genValue (ψ : Multiplicative ℤ →* ℝˣ) : ℝ := (ψ gen : ℝˣ)

/-- The value of a smooth curve at an element has as derivative the velocity times the value. -/
theorem hasDerivAt_value {c : ℝ → (Multiplicative ℤ →* ℝˣ)} (hc : IsSmoothCurve 𝓘(ℝ, ℝ) c)
    (γ : Multiplicative ℤ) : HasDerivAt (fun t => ((c t γ : ℝˣ) : ℝ))
      (@id ℝ (velocity 𝓘(ℝ, ℝ) c γ) * (c 0 γ : ℝ)) 0 := by
  have hd : DifferentiableAt ℝ (fun t => ((c t γ : ℝˣ) : ℝ)) 0 :=
    ((Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).contMDiffAt.comp 0 (hc.contMDiffAt γ)).contDiffAt
      |>.differentiableAt (by simp)
  have hu : HasDerivAt (fun t => ((c t γ * (c 0 γ)⁻¹ : ℝˣ) : ℝ))
      (deriv (fun t => ((c t γ : ℝˣ) : ℝ)) 0 * (↑(c 0 γ)⁻¹ : ℝ)) 0 := by
    simpa only [Units.val_mul] using hd.hasDerivAt.mul_const (↑(c 0 γ)⁻¹ : ℝ)
  have hv : @id ℝ (velocity 𝓘(ℝ, ℝ) c γ) =
      deriv (fun t => ((c t γ : ℝˣ) : ℝ)) 0 * (↑(c 0 γ)⁻¹ : ℝ) := Units.mfderiv_curve_apply_one hu
  rw [hv, Units.inv_mul_cancel_right]
  exact hd.hasDerivAt

end Goldman.RealLine

end
