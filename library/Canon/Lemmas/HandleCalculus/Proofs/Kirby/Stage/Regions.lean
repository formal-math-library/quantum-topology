/-
Walls, regions and dual ovals of the column level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Column
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Tubes

/-!
# The walls and the ovals of the column level

In the coordinates of the column level the wall of a row lies over the segment from the hole out
to the rim.  The oval of a row lies in a half-plane of constant phase and runs round both holes of
the row, across each of their walls once.

## Main definitions

* `HandleCalculus.Calculus.leftWall`, `HandleCalculus.Calculus.rightWall`,
  `HandleCalculus.Calculus.linkWall`: the spheres.
* `HandleCalculus.Calculus.leftRegion`: the part left of a vertical line.
* `HandleCalculus.Calculus.ovalChart`, `HandleCalculus.Calculus.IsOvalSystem`: the ovals.
* `HandleCalculus.Calculus.tubeNode`: tubes in a column level as a node.
* `HandleCalculus.Calculus.AreStepRelated`: nodes related by isotopies and slides of tubes.
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff
open Canon (ClosedOrientedManifold SphereThree)
open Kirby (secondCoord)
open Kirby.Straightening (join)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k n m : ℕ} {Y : ClosedOrientedManifold 3}

/-- The points over the segment from the left hole of the row to the rim. -/
def leftWall (k : ℕ) (j : Y.carrier → E4) (l : Fin k) : Set Y.carrier :=
  {y | (secondCoord (j y)).im = rowHeight k l ∧ (secondCoord (j y)).re ≤ -(1 / 8)}

/-- The points over the segment from the right hole of the row to the rim. -/
def rightWall (k : ℕ) (j : Y.carrier → E4) (l : Fin k) : Set Y.carrier :=
  {y | (secondCoord (j y)).im = rowHeight k l ∧ 1 / 8 ≤ (secondCoord (j y)).re}

/-- The points over the segment between the left holes of two rows. -/
def linkWall (k : ℕ) (j : Y.carrier → E4) (i i' : Fin k) : Set Y.carrier :=
  {y | (secondCoord (j y)).re = -(1 / 8) ∧
    (secondCoord (j y)).im ∈ Icc (rowHeight k i) (rowHeight k i')}

/-- The points left of the line at `-η`. -/
def leftRegion (j : Y.carrier → E4) (η : ℝ) : Set Y.carrier :=
  {y | (secondCoord (j y)).re < -η}

/-- The real line drawn into the interval `(-1, 1)`. -/
def squashReal (x : ℝ) : ℝ := x / √(1 + x ^ 2)

/-- A point of the plane drawn into a flat neighbourhood, of thickness `ε`, of the segment
through both holes of the row. -/
def ovalPoint (k : ℕ) (ε : ℝ) (l : Fin k) (u : ℂ) : ℂ :=
  ⟨9 / 20 * squashReal u.im, rowHeight k l + ε * (rowGap k / 4) * squashReal u.re⟩

/-- The chart of the square about the oval, in the coordinates of the unit sphere: the height
turns the phase. -/
def ovalChart (k : ℕ) (ε : ℝ) (l : Fin k) (p : ℂ × ℝ) : E4 :=
  join (√(1 - ‖(2 : ℝ) • ovalPoint k ε l p.1‖ ^ 2) • (Circle.exp (ε * p.2) : ℂ))
    ((2 : ℝ) • ovalPoint k ε l p.1)

/-- The tubes `b` are those of the ovals of one thickness, framed by the half-plane. -/
def IsOvalSystem (k : ℕ) (A : E4 ≃ₗᵢ[ℝ] E4) (ψ : SphereThree → Y.carrier)
    (b : Fin k → ℝ × ℂ → Y.carrier) : Prop :=
  ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ (l : Fin k) (s : ℝ) (w : ℂ) (q : SphereThree), ‖w‖ ≤ 1 →
    q.1 = A (ovalChart k ε l (Cerf.planarTube s w)) → b l (s, w) = ψ q

/-- Tubes in the level over the centres `c` as a node. -/
def tubeNode (k : ℕ) (c : Fin n → ℂ) (j : Y.carrier → E4) (T : Fin m → ℝ × ℂ → Y.carrier) :
    Cerf.Node E4 :=
  ⟨columnCut k c, m, fun i => j ∘ T i⟩

/-- The lower region of a node does not depend on the tubes. -/
theorem tubeNode_low_eq (k : ℕ) (c : Fin n → ℂ) (j : Y.carrier → E4)
    (T T' : Fin m → ℝ × ℂ → Y.carrier) : (tubeNode k c j T).low = (tubeNode k c j T').low := rfl

/-- The level of a node does not depend on the tubes. -/
theorem tubeNode_level_eq (k : ℕ) (c : Fin n → ℂ) (j : Y.carrier → E4)
    (T T' : Fin m → ℝ × ℂ → Y.carrier) : (tubeNode k c j T).level = (tubeNode k c j T').level := rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]

/-- The nodes are joined by isotopies of the tubes and slides of one over another. -/
def AreStepRelated (N N' : Cerf.Node M) : Prop :=
  Relation.EqvGen
    (fun A B : Cerf.Node M => A.IsRegular ∧ B.IsRegular ∧ (A.IsTubeIsotopy B ∨ A.IsSlide B)) N N'

end HandleCalculus.Calculus

end
