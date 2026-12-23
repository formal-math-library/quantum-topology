/-
Square roots of loops of complex numbers, spinors of frames, and lifts on the unit square.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.SpinorLift

/-!
# Signs of loops

The frame of the complement of a link in space extends over the solid tori of a surgery when the
loops of frames along the new meridians lift to loops of spinors.  This file has the notions by
which these lifts are counted.

## Main definitions

* `FurtherProofs.SurgeryFrame.HasRootSign`: the sign that a square root of a loop of non-zero
  complex numbers takes up.
* `FurtherProofs.SurgeryFrame.IsFrameSpinor`: the spinors of a frame.
* `FurtherProofs.SurgeryFrame.IsSquareLift`: a lift to spinors of a map of the torus to space
  without zeros, on the unit square, with the sign of its degree.
* `FurtherProofs.SurgeryFrame.IsTube`: open tubes in space.
* `FurtherProofs.SurgeryFrame.turn`: the rotations about the first axis.
-/

open Set Function PoleDegree FloerAnalysis.SpinClass ComplexConjugate
open scoped Topology

noncomputable section

namespace FurtherProofs.SurgeryFrame

/-- A continuous square root of `g` on the unit interval, at whose ends `g` has the same value, is
multiplied by `ε` from `0` to `1`. -/
def HasRootSign (g : ℝ → ℂ) (ε : ℂ) : Prop :=
  ∃ r : ℝ → ℂ, Continuous r ∧ (∀ s ∈ Icc (0 : ℝ) 1, r s ≠ 0 ∧ r s ^ 2 = g s) ∧ r 1 = ε * r 0

/-- The pair `s` is a spinor of `v`, and the vector `Y` has a positive normal coordinate in its
frame.  Such a pair is determined by `v` and `Y` up to a real factor. -/
def IsFrameSpinor (v Y : ℝ × ℂ) (s : ℂ × ℂ) : Prop :=
  IsSpinor v s ∧ 0 < (normal s Y).re ∧ (normal s Y).im = 0

/-- The map `S` lifts `V` to spinors without zeros on the unit square; opposite sides of the square
differ by the squares of `α` and `β`, and the two ways from a corner to the opposite one by the
sign `ν`, which is `1` exactly if the map of the torus given by `V` has an even degree. -/
structure IsSquareLift (V : ℝ × ℝ → ℝ × ℂ) (S : ℝ × ℝ → ℂ × ℂ) (α β : ℝ → ℂ) (ν : ℂ) : Prop where
  continuousOn : ContinuousOn S (Icc 0 1 ×ˢ Icc 0 1)
  isSpinor : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, V p ≠ 0 ∧ IsSpinor (V p) (S p) ∧ S p ≠ 0
  continuous_left : Continuous α
  continuous_right : Continuous β
  left : ∀ t ∈ Icc (0 : ℝ) 1, α t ≠ 0 ∧ S (1, t) = α t ^ 2 • S (0, t)
  right : ∀ s ∈ Icc (0 : ℝ) 1, β s ≠ 0 ∧ S (s, 1) = β s ^ 2 • S (s, 0)
  sign : ν = 1 ∨ ν = -1
  corner : β 1 * α 0 = ν * (α 1 * β 0)

/-- An open tube in space: a continuously differentiable map of period one in the first variable,
with injective derivatives, injective up to the period. -/
structure IsTube (τ : ℝ × ℂ → ℝ × ℂ) : Prop where
  contDiff : ContDiff ℝ 1 τ
  periodic : ∀ t z, τ (t + 1, z) = τ (t, z)
  injective_fderiv : ∀ p, Injective (fderiv ℝ τ p)
  eq_imp : ∀ p q, τ p = τ q → p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k

/-- The rotation about the first axis by the argument of `c`, multiplied by the modulus of `c`. -/
def turn (c : ℂ) : (ℝ × ℂ) →L[ℝ] ℝ × ℂ :=
  (‖c‖ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    ((ContinuousLinearMap.mul ℝ ℂ c).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))

/-- The value of the rotation. -/
theorem turn_apply (c : ℂ) (v : ℝ × ℂ) : turn c v = (‖c‖ * v.1, c * v.2) := rfl

end FurtherProofs.SurgeryFrame
