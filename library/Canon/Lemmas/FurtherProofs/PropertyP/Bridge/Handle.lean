/-
Holes with a handle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Hole
import Canon.AlgebraicTopology.EulerCharacteristic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Holes with a handle

In the product of an annulus and an interval let a surface be the annulus at height zero with one
handle.  Together with another annulus it is a closed surface of genus two.  A cylinder whose holes
contain such a surface contains a neck of genus two around it.

## Main definitions

* `FurtherProofs.PropertyP.capHeight`: a function of the height and the radius whose zeros are a
  closed curve, straight at the bottom.
* `FurtherProofs.PropertyP.closedUp Φ`: the surface `Φ = 0` is closed by an annulus.
* `FurtherProofs.PropertyP.IsHandle Φ`: the surface `Φ = 0` is an annulus with a handle.
* `FurtherProofs.PropertyP.planeHandle`, `FurtherProofs.PropertyP.annulusHandle`: a plane and an
  annulus with a handle.
* `FurtherProofs.PropertyP.HoledCylinder.IsHandleChart C κ t₀ δ Φ`: in the chart `κ` the hole of
  the cylinder is the surface `Φ = 0` at the time `t₀`.
-/

open scoped Manifold ContDiff
open Set Manifold AlgebraicTopology

noncomputable section

namespace FurtherProofs.PropertyP

/-- A function of the height `t` and of `x` which is `t` for `t ≤ 1` and `|x| ≤ 2`.  Its zeros are a
closed curve: the height is zero at the bottom and two at the top. -/
def capHeight (a : ℝ × ℝ) : ℝ :=
  a.1 * (1 - Real.exp 1 * expNegInvGlue (a.1 - 1)) -
    2 * Real.exp 1 * (expNegInvGlue (a.2 - 2) + expNegInvGlue (-a.2 - 2))

/-- The function of `(ζ, t)` whose zeros are the surface `Φ = 0` for `log ‖ζ‖ ∈ [-2, 2]`, closed by an
annulus. -/
def closedUp (Φ : ℂ × ℝ → ℝ) (y : ℂ × ℝ) : ℝ :=
  capHeight (y.2, Real.log ‖y.1‖) + (Φ y - y.2)

/-- **The zeros of `Φ` are an annulus with a handle**: `Φ` is the height but for a small box, and the
closed surface has genus two. -/
structure IsHandle (Φ : ℂ × ℝ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ Φ {y | y.1 ≠ 0}
  apply_eq {y : ℂ × ℝ} : y.1 ≠ 0 → 1 ≤ |Real.log ‖y.1‖| ∨ 1 / 2 ≤ |y.2| → Φ y = y.2
  fderiv_ne_zero {y : ℂ × ℝ} : y.1 ≠ 0 → Φ y = 0 → fderiv ℝ Φ y ≠ 0
  isConnected : IsConnected {y | y.1 ≠ 0 ∧ closedUp Φ y = 0}
  eulerCharacteristic_eq : eulerCharacteristic {y | y.1 ≠ 0 ∧ closedUp Φ y = 0} = -2

/-- The zeros of this function are a plane with a handle: for `‖z‖ < 1` the equation
`t ^ 3 - (1 - ‖z‖ ^ 2) * t + re (z ^ 2) = 0` can have three solutions `t`. -/
def planeHandle (y : ℂ × ℝ) : ℝ :=
  let α := (1 - Real.smoothTransition (‖y.1‖ ^ 2 - 3)) * (1 - Real.smoothTransition (y.2 ^ 2 - 4))
  α * (y.2 ^ 3 + (‖y.1‖ ^ 2 - 1) * y.2 +
    (1 - Real.smoothTransition (‖y.1‖ ^ 2 - 2)) * (y.1 ^ 2).re) + (1 - α) * y.2

/-- The zeros of this function are an annulus with a small handle. -/
def annulusHandle (y : ℂ × ℝ) : ℝ := planeHandle (2 * Complex.log y.1, 5 * y.2) / 5

/-- The product of an annulus and an interval. -/
def handleBox : Set (ℂ × ℝ) := {y | y.1 ≠ 0 ∧ |Real.log ‖y.1‖| < 4 ∧ |y.2| < 4}

/-- **A chart in which the hole has a handle**: the hole is the surface `Φ = 0` at the time `t₀`.  The
second label has odd degree along the annulus. -/
structure HoledCylinder.IsHandleChart (C : HoledCylinder) (κ : ℂ × ℝ → C) (t₀ δ : ℝ)
    (Φ : ℂ × ℝ → ℝ) : Prop where
  pos : 0 < δ
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ κ handleBox
  injOn : InjOn κ handleBox
  isLocalDiffeomorphAt {y : ℂ × ℝ} : y ∈ handleBox →
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ κ y
  mem_region {σ : ℝ} {y : ℂ × ℝ} : |σ| < 4 → y ∈ handleBox → (t₀ + δ * σ, κ y) ∈ C.region
  exists_right : ∃ r : ℂ × ℝ → ℂ, ContinuousOn r handleBox ∧
    ∀ y ∈ handleBox, C.right (κ y) = r y ^ 2 * y.1
  exists_left : ∃ (r : ℝ × ℂ × ℝ → ℂ) (m : ℕ),
    ContinuousOn r {p | |p.1| < 4 ∧ p.2 ∈ handleBox ∧ (p.1 ≠ 0 ∨ Φ p.2 ≠ 0)} ∧
    ∀ σ : ℝ, |σ| < 4 → ∀ y ∈ handleBox, σ ≠ 0 ∨ Φ y ≠ 0 →
      C.left (κ y) * C.hole (t₀ + δ * σ, κ y) = r (σ, y) ^ 2 * (y.1 ^ m * (σ + Φ y * Complex.I))
  hole_eq_zero {σ : ℝ} {y : ℂ × ℝ} : |σ| < 4 → y ∈ handleBox →
    (C.hole (t₀ + δ * σ, κ y) = 0 ↔ σ = 0 ∧ Φ y = 0)

end FurtherProofs.PropertyP
