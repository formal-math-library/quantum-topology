/-
Diagrams on lines that move in space.
-/
import Canon.Lemmas.Jacobi.Strands.Holonomy
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Diagrams on lines that move in space

The lines through the points `A i u` with the common direction `T u` move with the parameter `u`.
A configuration of a diagram on them and the parameter are numbered by the half-edges as for
vertical lines: three coordinates for a trivalent vertex, a height for a leg in units of `T u`, and
`u` for the root leg, whose height is zero.

## Main definitions

* `Jacobi.Strands.movingPoint`: the points of the vertices.
* `Jacobi.Strands.movingDensity`: the form of the diagram in the coordinates.
* `Jacobi.Strands.movingDomain`: the configurations with parameter in a set.
* `Jacobi.Strands.movingPieceDensity`, `Jacobi.Strands.movingPieceParameter`: for the pieces.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set

noncomputable section

namespace Jacobi.Strands

variable {t s n : ℕ} (T : ℝ → EuclideanSpace ℝ (Fin 3))
  (A : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (col : Fin s → Fin n) (root : Fin s)

/-- The points of the vertices. -/
def movingPoint (x : Coord t s) : Fin t ⊕ Fin s → EuclideanSpace ℝ (Fin 3) :=
  Sum.elim (fun a => WithLp.toLp 2 fun i => x (Sum.inl (a, i)))
    fun l => A (col l) (x (Sum.inr root)) + height root l x • T (x (Sum.inr root))

/-- The form of the diagram in the coordinates. -/
def movingDensity (D : Diagram (Fin t) (Fin s)) (x : Coord t s) : ℝ :=
  D.directionFormValue D.edgeTails (movingPoint T A col root x) fun a =>
    fderiv ℝ (movingPoint T A col root) x (Pi.single a 1)

/-- The configurations with parameter in `J` whose legs on each line are in their order. -/
def movingDomain (J : Set ℝ) : Set (Coord t s) :=
  {x | x (Sum.inr root) ∈ J ∧
    ∀ l l', col l = col l' → l < l' → height root l x < height root l' x}

theorem measurableSet_movingDomain {J : Set ℝ} (hJ : MeasurableSet J) :
    MeasurableSet (movingDomain (t := t) col root J) := by
  refine MeasurableSet.inter (s₁ := (fun x : Coord t s => x (Sum.inr root)) ⁻¹' J)
    ((measurable_pi_apply _) hJ) ?_
  show MeasurableSet {x : Coord t s | ∀ l l', col l = col l' → l < l' →
    height root l x < height root l' x}
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun l' =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_lt (SlopeSystem.continuous_affine (height root l)).measurable
        (SlopeSystem.continuous_affine (height root l')).measurable

/-- The form of a piece on the parameters in `J`, zero outside its configurations. -/
def movingPieceDensity (J : Set ℝ) (P : Piece n) : Coord P.t (P.s + 1) → ℝ :=
  (movingDomain P.col 0 J).indicator (movingDensity T A P.col 0 P.graph)

/-- The parameter of a configuration of a piece. -/
def movingPieceParameter (P : Piece n) (x : Coord P.t (P.s + 1)) : ℝ := x (Sum.inr 0)

end Jacobi.Strands

end
