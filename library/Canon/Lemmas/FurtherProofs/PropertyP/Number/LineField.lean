/-
Eigenlines of holomorphic endomorphisms on a cylinder.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Eigenlines on a cylinder

The complex numbers act on the quaternions from the right.  On the cylinder, the plane modulo the
translation by `2 i`, a connection with the components `a` and `b` and two imaginary functions `x`
and `y` are given, such that the endomorphism `v ↦ x v + y v i` is holomorphic and has the square
`-1`.  This file defines the holomorphic sections of its eigenlines which have limits at both ends.

## Main definitions

* `FurtherProofs.PropertyP.lineDbar`: the operator of Cauchy and Riemann.
* `FurtherProofs.PropertyP.IsLineField`: the endomorphisms.
* `FurtherProofs.PropertyP.HasEnds`: exponential convergence at both ends.
* `FurtherProofs.PropertyP.IsLineSection`: the sections.
-/

open Filter
open scoped ContDiff Quaternion Topology

noncomputable section

namespace FurtherProofs.PropertyP

/-- The operator of Cauchy and Riemann for the connection with the components `a` and `b`. -/
def lineDbar (a b s : ℂ → ℍ[ℝ]) (z : ℂ) : ℍ[ℝ] :=
  fderiv ℝ s z 1 + a z * s z + (fderiv ℝ s z Complex.I + b z * s z) * (Complex.I : ℂ)

/-- The endomorphism with the parts `x` and `y`. -/
def lineEnd (x y v : ℍ[ℝ]) : ℍ[ℝ] := x * v + y * v * (Complex.I : ℂ)

/-- On the cylinder the endomorphism with the parts `x` and `y` has the square `-1`, and it is
holomorphic for the connection with the components `a` and `b`. -/
structure IsLineField (a b x y : ℂ → ℍ[ℝ]) : Prop where
  contDiff : ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ y
  add (z : ℂ) : a (z + 2 * Complex.I) = a z ∧ b (z + 2 * Complex.I) = b z ∧
    x (z + 2 * Complex.I) = x z ∧ y (z + 2 * Complex.I) = y z
  re_eq (z : ℂ) : (a z).re = 0 ∧ (b z).re = 0 ∧ (x z).re = 0 ∧ (y z).re = 0
  sq_eq (z : ℂ) : x z * x z - y z * y z = -1
  mul_add (z : ℂ) : x z * y z + y z * x z = 0
  fderiv_left (z : ℂ) : fderiv ℝ x z 1 + ⁅a z, x z⁆ = fderiv ℝ y z Complex.I + ⁅b z, y z⁆
  fderiv_right (z : ℂ) : fderiv ℝ y z 1 + ⁅a z, y z⁆ = -(fderiv ℝ x z Complex.I + ⁅b z, x z⁆)

/-- The map `f` tends to `a` on the left and to `b` on the right, exponentially. -/
def HasEnds {W : Type*} [NormedAddCommGroup W] (C δ : ℝ) (f : ℂ → W) (a b : W) : Prop :=
  ∀ z, ‖f z - if z.re < 0 then a else b‖ ≤ C * Real.exp (-(δ * |z.re|))

/-- A holomorphic section without zeros of the line on which the endomorphism is `i`, with the limit
`v` on the left and, up to the factor `exp (π d z)`, the limit `w` on the right. -/
structure IsLineSection (a b x y : ℂ → ℍ[ℝ]) (d : ℤ) (s : ℂ → ℍ[ℝ]) (v w : ℍ[ℝ]) : Prop where
  contDiff : ContDiff ℝ ∞ s
  add (z : ℂ) : s (z + 2 * Complex.I) = s z
  ne_zero (z : ℂ) : s z ≠ 0
  lineEnd_eq (z : ℂ) : lineEnd (x z) (y z) (s z) = s z * (Complex.I : ℂ)
  lineDbar_eq (z : ℂ) : lineDbar a b s z = 0
  tendsto_left : Tendsto s (comap Complex.re atBot) (𝓝 v)
  tendsto_right :
    Tendsto (fun z => s z * (Complex.exp (Real.pi * d * z) : ℂ)) (comap Complex.re atTop) (𝓝 w)

end FurtherProofs.PropertyP
