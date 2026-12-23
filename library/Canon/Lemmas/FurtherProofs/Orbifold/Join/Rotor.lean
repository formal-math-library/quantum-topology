/-
Rotations which make a full turn across a surface.
-/
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Rotations across a surface

Let a surface `S` lie in `Y` with a collar, and let `ξ` be a function on `S` whose values are
imaginary units.  Across the collar the rotations of the imaginary quaternions about the axis `ξ`
make a full turn.  The unit quaternions of these rotations run from `1` to `-1`.

## Main definitions

* `FurtherProofs.Orbifold.Join.rotor t ξ`: the unit quaternion of a rotation.
* `FurtherProofs.Orbifold.Join.collarRotor w ξ`: the full turn across the collar `w`.
* `FurtherProofs.Orbifold.Join.ringRotor ξ`: the full turn on the product of `S` and the circle.
-/

open scoped Quaternion Real

noncomputable section

namespace FurtherProofs.Orbifold.Join

/-- For an imaginary unit `ξ` the conjugation by this quaternion is the rotation by the angle
`2 * π * t` about the axis `ξ`. -/
def rotor (t : ℝ) (ξ : ℍ[ℝ]) : ℍ[ℝ] := Real.cos (π * t) + Real.sin (π * t) • ξ

variable {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y]

open scoped Classical in
/-- Across the collar `w` the rotations about the axis `ξ` make a full turn. -/
def collarRotor (w : OpenPartialHomeomorph (ℝ × S) Y) (ξ : S → ℍ[ℝ]) (y : Y) : ℍ[ℝ] :=
  if y ∈ w.target then rotor (Real.smoothTransition (((w.symm y).1 + 1) / 2)) (ξ (w.symm y).2)
    else 1

open scoped Classical in
/-- Across the lower half of the circle the rotations about the axis `ξ` make a full turn. -/
def ringRotor (ξ : S → ℍ[ℝ]) (p : S × Circle) : ℍ[ℝ] :=
  if (p.2 : ℂ).im < 0 then rotor (Real.smoothTransition ((p.2 : ℂ).re + 1 / 2)) (ξ p.1) else 1

end FurtherProofs.Orbifold.Join
