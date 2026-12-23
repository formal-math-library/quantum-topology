/-
Cylindrical structures that act on all contact planes by one real matrix, and the one that comes
from the affine quadric.
-/
import Canon.KnotContact.DiscWeight.Direction
import Canon.KnotContact.PuncturedDisc
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# The structure of the quadric

A point `(q, p)` of the symplectisation of `ST*ℝ³` is the unit covector `e = p / ‖p‖`, the
level `z = ⟪q, e⟫` and the covector `y = q - z e` of the sphere at `e`.  So the symplectisation
is the cotangent bundle of the sphere times the complex plane, and the cotangent bundle is the
quadric `w ⬝ w = 1` in `ℂ³` by `w = √(1 + ‖y‖²) e + i y`.  The product structure is cylindrical, and
discs are pairs of a holomorphic map to the quadric and a holomorphic function.

## Main definitions

* `KnotContact.planarStructure a b`: the structure given on all contact planes by the matrix with
  the first row `a`, `b`.
* `KnotContact.quadricStructure κ`: the structure of the quadric where `κ = 1`, the standard one
  where `κ = 0`.
* `KnotContact.quadricPoint`, `KnotContact.quadricHeight`: the coordinates `w` and
  `log ‖p‖ - √(1 + ‖y‖²) + i z`.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- The level of a point over the plane through the origin that a covector annihilates. -/
def level (x : Phase) : ℝ :=
  ⟪x.1, direction x⟫

/-- The position of a point in the plane that a covector annihilates. -/
def foot (x : Phase) : Space :=
  x.1 - level x • direction x

/-- The almost complex structure that sends the direction of the symplectisation to the Reeb field
and the vector `(v, ‖p‖ w)` of a contact plane to `(a v + b w, -‖p‖ ((1 + a²) / b v + a w))`. -/
def planarStructure (a b : Phase → ℝ) (x : Phase) : Phase →L[ℝ] Phase :=
  let σ : Phase →L[ℝ] ℝ := (innerSL ℝ (direction x)).comp (ContinuousLinearMap.fst ℝ Space Space)
  let τ : Phase →L[ℝ] ℝ :=
    ‖x.2‖⁻¹ • (innerSL ℝ (direction x)).comp (ContinuousLinearMap.snd ℝ Space Space)
  let v := ContinuousLinearMap.fst ℝ Space Space - σ.smulRight (direction x)
  let w := ‖x.2‖⁻¹ • ContinuousLinearMap.snd ℝ Space Space - τ.smulRight (direction x)
  (τ.smulRight (direction x) + a x • v + b x • w).prod
    (-(σ.smulRight x.2) - ‖x.2‖ • (((1 + a x ^ 2) / b x) • v + a x • w))

/-- The structure of the quadric where `κ` is one, and the standard one where it is zero. -/
def quadricStructure (κ : Space → ℝ) : Phase → Phase →L[ℝ] Phase :=
  planarStructure (fun x => -(κ x.1 * level x / √(1 + ‖foot x‖ ^ 2))) fun x =>
    1 - κ x.1 + κ x.1 * (√(1 + ‖foot x‖ ^ 2) + level x ^ 2 / √(1 + ‖foot x‖ ^ 2))

/-- The point of the quadric `w ⬝ w = 1` over which a covector lies. -/
def quadricPoint (x : Phase) (i : Fin 3) : ℂ :=
  (√(1 + ‖foot x‖ ^ 2) * direction x i : ℝ) + (foot x i : ℝ) * Complex.I

/-- The complex coordinate in the direction of the symplectisation and of the Reeb field. -/
def quadricHeight (x : Phase) : ℂ :=
  (Real.log ‖x.2‖ - √(1 + ‖foot x‖ ^ 2) : ℝ) + level x * Complex.I

end KnotContact

end
