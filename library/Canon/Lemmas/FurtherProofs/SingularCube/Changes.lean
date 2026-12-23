/-
The surface of all changes of a cube and its local equations.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Surface
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Cone
import Canon.Lemmas.FurtherProofs.SingularCube.Graphs

/-!
# The surface of the changes of a cube

The links of a cube agree off `N` balls, and in each ball they are one of three pictures.  All of
them lie in one surface in the line times the 3-manifold, in which each ball shows the pictures
`m`, …, `1`, `0` modulo three one after the other.  The surface has a system of local equations
which does not depend on the time except in the boxes of the changes.

## Main definitions

* `FurtherProofs.SingularCube.SaddleEquations`: equations of the pictures and of their changes.
* `FurtherProofs.SingularCube.IsSaddleCube L φ`: the links `L` of a cube with the balls `φ`.
* `FurtherProofs.SingularCube.CubeEquations T L φ`: equations of these links.
* `FurtherProofs.SingularCube.pictures v`: the pictures `v` modulo three.
* `FurtherProofs.SingularCube.stillRegion φ v`: the part of the cylinder with the pictures `v`.
* `FurtherProofs.SingularCube.totalSurface m L φ`: the surface.
-/

open Set Function Metric Manifold
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

open InstantonFloer.CubeExample

/-- Equations of the three pictures and of the changes from `j` to `j - 1`, which last from the time
`0` to the time `1`.  They agree, up to factors and conjugation, wherever nothing changes. -/
structure SaddleEquations where
  /-- The equations of the pictures. -/
  still : ZMod 3 → EuclideanSpace ℝ (Fin 3) → ℂ
  /-- The equations of the changes. -/
  moving : ZMod 3 → ℝ × EuclideanSpace ℝ (Fin 3) → ℂ
  isEquation_still (j : ZMod 3) :
    IsEquation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) {q | turnEquation j (0, q) = 0} (still j)
  isEquation_moving (j : ZMod 3) :
    IsEquation 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) {x | turnEquation j x = 0} (moving j)
  isConformalAt_still (j k : ZMod 3) {q : EuclideanSpace ℝ (Fin 3)} : 1 ≤ ‖q‖ →
    IsConformalAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (still j) (still k) q
  isConformalAt_early (j : ZMod 3) {x : ℝ × EuclideanSpace ℝ (Fin 3)} : x.1 ≤ 0 ∨ 1 ≤ ‖x.2‖ →
    IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (moving j) (still j ∘ Prod.snd) x
  isConformalAt_late (j : ZMod 3) {x : ℝ × EuclideanSpace ℝ (Fin 3)} : 1 ≤ x.1 ∨ 1 ≤ ‖x.2‖ →
    IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (moving j) (still (j - 1) ∘ Prod.snd) x

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {N : ℕ}

/-- The links `L v` agree off the disjoint balls `φ i`, and `L v` shows the picture `v i` in the
ball `φ i`. -/
structure IsSaddleCube (L : (Fin N → Fin 3) → Set Y)
    (φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y) : Prop where
  isLocalDiffeomorph (i : Fin N) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ (φ i)
  injOn (i : Fin N) : InjOn (φ i) (closedBall 0 2)
  disjoint : Pairwise fun i j => Disjoint (φ i '' closedBall 0 2) (φ j '' closedBall 0 2)
  exists_isEquation (v : Fin N → Fin 3) : ∃ g, IsEquation (𝓡 3) (L v) g
  mem_iff (v : Fin N → Fin 3) (i : Fin N) {q : EuclideanSpace ℝ (Fin 3)} : ‖q‖ ≤ 2 →
    (φ i q ∈ L v ↔ turnEquation (v i) (0, q) = 0)
  mem_iff_of_notMem (v w : Fin N → Fin 3) {y : Y} : y ∉ ⋃ i, φ i '' closedBall 0 1 →
    (y ∈ L v ↔ y ∈ L w)

/-- Equations of the links of a cube, which depend on the pictures only in the balls. -/
structure CubeEquations (T : SaddleEquations) (L : (Fin N → Fin 3) → Set Y)
    (φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y) where
  /-- The equations. -/
  equation : (Fin N → Fin 3) → Y → ℂ
  isEquation (v : Fin N → Fin 3) : IsEquation (𝓡 3) (L v) (equation v)
  isConformalAt_ball (v : Fin N → Fin 3) (i : Fin N) {q : EuclideanSpace ℝ (Fin 3)} :
    ‖q‖ ≤ 3 / 2 →
      IsConformalAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (equation v ∘ φ i) (T.still (v i)) q
  isConformalAt (v w : Fin N → Fin 3) {y : Y} : y ∉ ⋃ i, φ i '' ball 0 1 →
    IsConformalAt (𝓡 3) (equation v) (equation w) y

variable {m : ℕ}

/-- The pictures `v` modulo three. -/
def pictures (v : Fin N → Fin (m + 1)) : Fin N → Fin 3 := fun i => ((v i : ℕ) : ZMod 3)

/-- The times at which the ball `i` shows the picture `a`. -/
def restTimes (i : Fin N) (a : Fin (m + 1)) : Set ℝ :=
  {s | ∀ j : Fin m, (a ≤ j.castSucc → eventTime i j + 1 < s) ∧ (j.succ ≤ a → s < eventTime i j)}

/-- The places and times at which the balls show the pictures `v`. -/
def stillRegion (φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y) (v : Fin N → Fin (m + 1)) :
    Set (ℝ × Y) :=
  {p | ∀ i, p.2 ∈ φ i '' closedBall 0 1 → p.1 ∈ restTimes i (v i)}

/-- The places and times of the change in the ball `i` from the picture `j + 1` to the picture `j`,
with times of rest before and after it. -/
def changeBox (φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y) (x : Fin N × Fin m) : Set (ℝ × Y) :=
  ball (eventTime x.1 x.2 + 1 / 2) (period m x.1 / 2) ×ˢ (φ x.1 '' ball 0 (3 / 2))

/-- The equation of a change in its ball. -/
def changeEquation (T : SaddleEquations) (φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y)
    (x : Fin N × Fin m) (p : ℝ × Y) : ℂ :=
  T.moving (x.2 + 1 : ℕ) (p.1 - eventTime x.1 x.2, invFunOn (φ x.1) (ball 0 (3 / 2)) p.2)

/-- The surface of all changes, if each ball shows the pictures `m`, …, `1`, `0`. -/
def totalSurface (m : ℕ) (L : (Fin N → Fin 3) → Set Y)
    (φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y) : Set (ℝ × Y) :=
  {p | (∃ v : Fin N → Fin (m + 1), p ∈ stillRegion φ v ∧ p.2 ∈ L (pictures v)) ∨
    ∃ (i : Fin N) (j : Fin m) (q : _), p ∈ changeBox φ (i, j) ∧ ‖q‖ < 3 / 2 ∧ φ i q = p.2 ∧
      turnEquation (j + 1 : ℕ) (p.1 - eventTime i j, q) = 0}

end FurtherProofs.SingularCube
