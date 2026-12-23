/-
Winding numbers, switched potentials and the one complex border of the operators of ends.
-/
import Canon.Lemmas.FloerApplications.Taubes.CanonicalFraming
import Canon.Lemmas.FloerApplications.Taubes.CylinderCauchy
import Canon.Lemmas.FloerApplications.Taubes.CylinderEquation

/-!
# The border that frames every deformed operator of an end

Before time `-1` a switched potential is a scalar `σ`, so a solution there is a solution of degree
`n` times a holomorphic function of `exp (2π (s + i t))`.  The complex border of a class `k`
reads it at `k + 1 - m` points far back, for the least admitted degree `m`, or supplies the
missing degrees, and the winding shows that this border is injective whenever the potential after
time `0` rotates below `k + 1`.

## Main definitions and results

* `FarFloer.Taubes.winding`, `regularWinding`: windings on a circle.
* `FarFloer.Taubes.IsSwitched V S σ`, `RotatesBelow S k`: the two hypotheses.
* `FarFloer.Taubes.endBorder σ k`: the border.
* `FarFloer.Taubes.isLinearOn_cylinderOperator`: linearity on the admitted fields.
-/

open scoped ContDiff RealInnerProductSpace
open Set SingularInstanton

noncomputable section

namespace FarFloer.Taubes

/-- The winding, times `2π`, of a loop without zeros. -/
def winding (η : ℝ → ℂ) : ℝ := ∫ t in (0 : ℝ)..1, (deriv η t / η t).im

/-- The winding of a field on the circle at `s`, regularised at its zeros. -/
def regularWinding (v : CylinderField) (ε s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (circleDerivative v s t * (starRingEnd ℂ) (v s t)).im / (‖v s t‖ ^ 2 + ε)

/-- The coordinate `exp (2π (s + i t))`. -/
abbrev discPoint (s t : ℝ) : ℂ := phase (-s) (-t)

/-- The mean of a periodic function. -/
def mean (σ : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..1, σ t

/-- The solution of `∂ₛ + i ∂ₜ + σ` of degree `n`. -/
def leftMode (σ : ℝ → ℝ) (n : ℤ) : CylinderField := fun s t =>
  Complex.exp (((-mean σ * s : ℝ) : ℂ) + (((∫ x in (0 : ℝ)..t, σ x) - mean σ * t : ℝ) : ℂ) *
    Complex.I) * discPoint s t ^ n

/-- A potential that is the scalar `σ` before time `-1` and `S` after time `0`. -/
structure IsSwitched (V : ℝ → ℝ → ℂ →L[ℝ] ℂ) (S : ℝ → ℂ →L[ℝ] ℂ) (σ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (fun q : ℝ × ℝ => V q.1 q.2)
  periodic : ∀ s, Function.Periodic (V s) 1
  symm : ∀ s t v w, ⟪V s t v, w⟫ = ⟪v, V s t w⟫
  pos : ∀ s ≥ 0, ∀ t, V s t = S t
  neg : ∀ s ≤ -1, ∀ t, V s t = (σ t : ℂ) • ContinuousLinearMap.id ℝ ℂ

/-- Loops that rotate no faster than the equation of `S` wind less than `2π (k + 1)`. -/
def RotatesBelow (S : ℝ → ℂ →L[ℝ] ℂ) (k : ℤ) : Prop :=
  ∃ κ > 0, ∀ (η : ℝ → ℂ) (δ : ℝ → ℝ), ContDiff ℝ 1 η → Function.Periodic η 1 → (∀ t, η t ≠ 0) →
    Continuous δ → (∀ t, 0 ≤ δ t) → (∫ t in (0 : ℝ)..1, δ t) ≤ κ →
    (∀ t, (deriv η t / η t).im ≤ ⟪S t (η t), η t⟫ / ‖η t‖ ^ 2 + δ t) →
    winding η ≤ 2 * Real.pi * (k + 1) - κ

/-- The level of the left end: the least degree of a solution that grows subexponentially. -/
def leftDegree (σ : ℝ → ℝ) : ℤ := ⌈mean σ / (2 * Real.pi)⌉

/-- The complex border for the class `k`: values at `k + 1 - m` points far back, or, if this is
negative, the vectors of the missing degrees. -/
def endBorder (σ : ℝ → ℝ) (k : ℤ) : Border CylinderField CylinderField :=
  Border.ofComplex (fun f s t => Complex.I * f s t) (leftDegree σ - (k + 1)).toNat
    (k + 1 - leftDegree σ).toNat
    (fun j s t => (deriv (fun s' : ℝ => Real.smoothTransition (s' + 3)) s : ℂ) *
      leftMode σ (k + 1 + (j : ℕ)) s t)
    (fun f i => f (-3) ((i : ℕ) / ((k + 1 - leftDegree σ).toNat : ℝ))) 0

/-- On the admitted functions the operator with any potential is linear. -/
theorem isLinearOn_cylinderOperator (V : ℝ → ℝ → ℂ →L[ℝ] ℂ) :
    IsLinearOn (cylinderOperator V) cylinderFields cylinderFields := by
  refine ⟨⟨cylinderSubmodule, rfl, fun u v => ?_, fun r u => ?_⟩, cylinderSubmodule, rfl⟩
  · funext s t
    have hu := isPeriodicField_of_mem u.2
    have hv := isPeriodicField_of_mem v.2
    show cylinderOperator V ((u : CylinderField) + v) s t = _
    simp only [Pi.add_apply, cylinderOperator]
    have e1 : deriv (fun s' => (u : CylinderField) s' t + (v : CylinderField) s' t) s = _ :=
      deriv_fun_add (hu.hasDerivAt_fst s t).differentiableAt (hv.hasDerivAt_fst s t).differentiableAt
    have e2 : deriv ((u : CylinderField) s + (v : CylinderField) s) t = _ :=
      deriv_add (hu.hasDerivAt_snd s t).differentiableAt (hv.hasDerivAt_snd s t).differentiableAt
    rw [e1, e2, map_add]
    ring
  · funext s t
    have hu := isPeriodicField_of_mem u.2
    show cylinderOperator V (r • (u : CylinderField)) s t = _
    simp only [Pi.smul_apply, cylinderOperator]
    have e1 : deriv (fun s' => r • (u : CylinderField) s' t) s = _ :=
      deriv_fun_const_smul r (hu.hasDerivAt_fst s t).differentiableAt
    have e2 : deriv (r • (u : CylinderField) s) t = _ :=
      deriv_const_smul r (hu.hasDerivAt_snd s t).differentiableAt
    rw [e1, e2, map_smul]
    simp only [Complex.real_smul]
    ring

end FarFloer.Taubes

end
