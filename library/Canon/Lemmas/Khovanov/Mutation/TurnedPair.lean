/-
Two links that differ by a half turn of the unit ball in a standard cylinder.
-/
import Canon.Diagram.Projection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Links that differ by a half turn inside the unit cylinder

The wall of the cylinder `x² + y² = 1` meets a link `L` in the four points `(±a, ±a, 0)` with
`a = √2 / 2`, along horizontal radial segments.  A second link `L'` agrees with `L` outside the
cylinder and is inside its image under the half turn about one of the coordinate axes.  This is
the position of a pair of mutants from which the two diagram codes of a mutation are read off.

## Main definitions

* `Knot.axisTurn a`: the half turn of space about the `a`-th coordinate axis.
* `Knot.wallPoint k`: the four points on the wall, numbered counterclockwise.
* `Knot.axisPerm a`: the permutation of the four points by the half turn about the `a`-th axis.
* `Knot.TurnedPair L L'`: the data of such a pair of links.
-/

open scoped Manifold

noncomputable section

namespace Knot

/-- The half turn of space about the `a`-th coordinate axis: it keeps the `a`-th coordinate and
changes the sign of the two others. -/
def axisTurn (a : Fin 3) : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 fun j => if j = a then p j else -p j
      map_add' := fun p q => by
        ext j
        by_cases h : j = a <;> simp [h, add_comm]
      map_smul' := fun c p => by
        ext j
        by_cases h : j = a <;> simp [h]
      invFun := fun p => WithLp.toLp 2 fun j => if j = a then p j else -p j
      left_inv := fun p => by
        ext j
        by_cases h : j = a <;> simp [h]
      right_inv := fun p => by
        ext j
        by_cases h : j = a <;> simp [h] }

/-- The half turn about an axis keeps that coordinate and negates the others. -/
theorem axisTurn_apply (a : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    axisTurn a p j = if j = a then p j else -p j :=
  rfl

/-- A half turn is its own inverse. -/
@[simp]
theorem axisTurn_axisTurn (a : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    axisTurn a (axisTurn a p) = p := by
  ext j
  by_cases h : j = a <;> simp [axisTurn_apply, h]

/-- A half turn about a coordinate axis keeps the distance from the vertical axis. -/
theorem norm_vertProj_axisTurn (a : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖Diagram.vertProj (axisTurn a p)‖ = ‖Diagram.vertProj p‖ := by
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Diagram.vertProj]
  fin_cases a <;> simp [axisTurn_apply]

/-- The four points on the wall of the cylinder at height `0` and at the angles
`π / 4 + k π / 2`. -/
def wallPoint (k : ZMod 4) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(if k = 0 ∨ k = 3 then Real.sqrt 2 / 2 else -(Real.sqrt 2 / 2)),
    (if k = 0 ∨ k = 1 then Real.sqrt 2 / 2 else -(Real.sqrt 2 / 2)), 0]

/-- The permutation of the four points on the wall by the half turn about an axis. -/
def axisPerm : Fin 3 → ZMod 4 → ZMod 4
  | 0 => fun k => 3 - k
  | 1 => fun k => 1 - k
  | 2 => fun k => k + 2

/-- The half turn about an axis permutes the four points on the wall by `Knot.axisPerm`. -/
theorem axisTurn_wallPoint (a : Fin 3) (k : ZMod 4) :
    axisTurn a (wallPoint k) = wallPoint (axisPerm a k) := by
  have hk : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  obtain rfl | rfl | rfl := (by decide : ∀ b : Fin 3, b = 0 ∨ b = 1 ∨ b = 2) a <;>
    obtain rfl | rfl | rfl | rfl := hk k <;> ext j <;> fin_cases j <;>
    simp +decide [axisTurn_apply, wallPoint]

variable {n n' : ℕ}

/-- The data of two links of which the second agrees with the first outside the cylinder
`x² + y² = 1` and is inside its image under a half turn about a coordinate axis, the first link
meeting a neighbourhood of the wall in four horizontal radial segments only.  The directions of
the second link are those of the first outside and, after the turn, all equal or all opposite to
them inside. -/
structure TurnedPair
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n') where
  /-- The axis of the half turn. -/
  axis : Fin 3
  /-- The half width of the neighbourhood of the wall. -/
  width : ℝ
  /-- The neighbourhood of the wall has positive width. -/
  width_pos : 0 < width
  /-- The neighbourhood of the wall misses the vertical axis. -/
  width_lt : width < 1
  /-- Near the wall the first link consists of the four radial segments. -/
  mem_wall : ∀ x, |‖Diagram.vertProj x‖ - 1| ≤ width →
    (x ∈ L.carrier ↔ ∃ k, x = ‖Diagram.vertProj x‖ • wallPoint k)
  /-- Inside the cylinder the second link is the turned first link. -/
  mem_inside : ∀ x, ‖Diagram.vertProj x‖ < 1 → (x ∈ L'.carrier ↔ axisTurn axis x ∈ L.carrier)
  /-- On the wall and outside, the two links agree. -/
  mem_outside : ∀ x, 1 ≤ ‖Diagram.vertProj x‖ → (x ∈ L'.carrier ↔ x ∈ L.carrier)
  /-- Whether the directions inside are opposite to the turned directions. -/
  insideReversed : Bool
  /-- Inside the cylinder the directions are all kept or all reversed by the turn. -/
  deriv_inside : ∀ i s i' s', ‖Diagram.vertProj (L i s)‖ < 1 → L' i' s' = axisTurn axis (L i s) →
    ∃ c : ℝ, 0 < c ∧ deriv (L' i') s' =
      (if insideReversed then -c else c) • axisTurn axis (deriv (L i) s)
  /-- Outside the cylinder the directions are kept. -/
  deriv_outside : ∀ i s i' s', 1 < ‖Diagram.vertProj (L i s)‖ → L' i' s' = L i s →
    ∃ c : ℝ, 0 < c ∧ deriv (L' i') s' = c • deriv (L i) s

end Knot
