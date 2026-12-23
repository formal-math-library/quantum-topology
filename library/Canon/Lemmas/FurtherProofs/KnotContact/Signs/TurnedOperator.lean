/-
An operator with one end, seen from a boundary point.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedStar
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PointOperator

/-!
# Operators turned about

The half plane is turned about by `z ↦ -1 / z`, so an operator with one end becomes a problem with
one puncture, at the origin, whose end at infinity is a boundary point of the closed disc.  There
the boundary condition is made real, and the frame is that of `pointOperator`.

## Main definitions

* `KnotContact.EndOperator.IsFarFrame`: changes of frame near infinity.
* `KnotContact.EndOperator.turned`: the operator turned about, with translation at the neck as added
  unknown.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

namespace EndOperator

variable (C' : EndOperator)

/-- A change of frame of the half plane that extends to its point at infinity.  It is the identity
up to the radius `ρ`, and beyond the radius `2 * ρ` it makes the boundary condition of `C'`, in the
coordinate `-1 / z`, that of the constant real frame. -/
structure IsFarFrame (ρ : ℝ) (Θ : ℂ → Vec →L[ℂ] Vec) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ Θ upperHalf
  bijective : ∀ z ∈ upperHalf, Function.Bijective (Θ z)
  eq_id : ∀ z ∈ upperHalf, ‖z‖ ≤ ρ → Θ z = .id ℂ Vec
  exists_extension : ∃ Ψ : ℂ → Vec →L[ℂ] Vec, ContDiffOn ℝ ∞ Ψ upperHalf ∧
    (∀ z ∈ upperHalf, Function.Bijective (Ψ z)) ∧ ∀ z ∈ upperHalf, z ≠ 0 → Ψ z = Θ (invert z)
  frame_eq : ∀ s : ℝ, 2 * ρ ≤ |s| → ∀ v, C'.frame (-1 / s) v = Θ s fun i => (v i : ℂ)

/-- The operator `C'` in the coordinate `-1 / z`, in the frame `Θ` and, near infinity, that of a
boundary point.  The added unknown is translation by `r` at the neck, cut off at the radius `R`. -/
def turned (r : Vec) (R ρ : ℝ) (Θ : ℂ → Vec →L[ℂ] Vec) : DiscProblem where
  arity := 1
  puncture _ := 0
  frame s := ((Θ s).inverse.restrictScalars ℝ).comp (C'.frame (-1 / s))
  potential := gaugePotential (pointFrame (2 * ρ)) (gaugePotential Θ (invertForm C'.potential))
  radial := Pi.single 0 1
  unknowns := 1
  image _ := invertForm (C'.operator (neckVariation r R))

end EndOperator

end KnotContact

end
