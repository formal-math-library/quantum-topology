/-
A cut surface with its stems, drawn in the plane.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Planar.SideWords
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.DrawnTurns
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.HoledPlane

/-!
# Drawings of a cut surface

A drawing of a surface cut along `n` circles, less a basepoint, carries it onto the plane less `2 n`
closed round discs, the basepoint to infinity.  Next to a circle it extends across it from each of
the two sides: the left side of the circle `i` goes round the rim of the disc `sideA i`, clockwise,
and the right side round that of `sideB i`.  The far part of the plane lies in a disc about the
basepoint, and the zeros of a section are drawn farther out.  Regular stems run from the basepoint
to the circles and arrive along them from the left.

## Main definitions

* `FloerTheory.AbsoluteGrading.cutDomain z a`: the cut surface less the basepoint.
* `FloerTheory.AbsoluteGrading.CutDrawing z D a σ stem β`: a drawing.
-/

noncomputable section

open Set Filter FloerAnalysis FloerAnalysis.IND HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Topology

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : ℕ}

/-- The surface less the circles and the basepoint. -/
def cutDomain (z : S) (a : Fin n → Circle → S) : Set S := (insert z (⋃ i, range (a i)))ᶜ

/-- **A drawing** of the surface cut along the circles `a`, with the disc `D` about the basepoint
`z`, the section `σ` and the stems to the points at the angles `β`. -/
structure CutDrawing (z : S) (D : Set S) (a : Fin n → Circle → S) (σ : S → ℂ)
    (stem : Fin n → ℝ → S) (β : Fin n → ℝ) where
  /-- The drawing. -/
  draw : S → ℂ
  /-- The centres of the discs. -/
  centre : Fin (n * 2) → ℂ
  /-- Their radii. -/
  radius : Fin (n * 2) → ℝ
  /-- They are positive. -/
  radius_pos : ∀ q, 0 < radius q
  /-- The discs are apart. -/
  separated : Pairwise fun p q => radius p + radius q < ‖centre p - centre q‖
  /-- The distance from which the plane lies in the disc. -/
  far : ℝ
  /-- The discs are nearer. -/
  lt_far : ∀ q, ‖centre q‖ + radius q < far
  /-- The drawing is continuously differentiable. -/
  smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 draw (cutDomain z a)
  /-- It keeps the orientation. -/
  preserves : IsOrientationPreservingOn draw (cutDomain z a)
  /-- It is injective. -/
  injOn : InjOn draw (cutDomain z a)
  /-- Its image is the plane less the closed discs. -/
  image_eq : draw '' cutDomain z a = {w | ∀ q, radius q < ‖w - centre q‖}
  /-- The far part lies in the disc. -/
  mem_of_far : ∀ x ∈ cutDomain z a, far ≤ ‖draw x‖ → x ∈ D
  /-- The zeros of the section are drawn farther out. -/
  far_of_zero : ∀ x ∈ cutDomain z a, σ x = 0 → far < ‖draw x‖
  /-- The extension from a side. -/
  sideMap : Fin (n * 2) → S → ℂ
  /-- Where it is used. -/
  sideSet : Fin (n * 2) → Set S
  /-- That is open. -/
  isOpen_sideSet : ∀ q, IsOpen (sideSet q)
  /-- Its circle lies there. -/
  range_subset : ∀ i, range (a i) ⊆ sideSet (sideA i) ∩ sideSet (sideB i)
  /-- The extension is continuously differentiable. -/
  sideMap_smooth : ∀ q, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (sideMap q) (sideSet q)
  /-- It keeps the orientation. -/
  sideMap_preserves : ∀ q, IsOrientationPreservingOn (sideMap q) (sideSet q)
  /-- It is injective. -/
  sideMap_injOn : ∀ q, InjOn (sideMap q) (sideSet q)
  /-- Exactly the circle of the left side goes to its rim. -/
  sideA_rim : ∀ i, ∀ x ∈ sideSet (sideA i),
    ‖sideMap (sideA i) x - centre (sideA i)‖ = radius (sideA i) ↔ x ∈ range (a i)
  /-- Exactly the circle of the right side goes to its rim. -/
  sideB_rim : ∀ i, ∀ x ∈ sideSet (sideB i),
    ‖sideMap (sideB i) x - centre (sideB i)‖ = radius (sideB i) ↔ x ∈ range (a i)
  /-- Outside the disc it is the drawing. -/
  sideMap_eq : ∀ q, ∀ x ∈ sideSet q, radius q < ‖sideMap q x - centre q‖ →
    x ∈ cutDomain z a ∧ draw x = sideMap q x
  /-- The left side goes round clockwise. -/
  turns_sideA : ∀ i, loopTurns (fun t => sideMap (sideA i) (a i t) - centre (sideA i)) = -1
  /-- The right side goes round counterclockwise. -/
  turns_sideB : ∀ i, loopTurns (fun t => sideMap (sideB i) (a i t) - centre (sideB i)) = 1
  /-- A regular path along each stem. -/
  track : Fin n → ℝ → S
  /-- It is continuously differentiable. -/
  track_smooth : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (track i)
  /-- It is the stem between its ends. -/
  track_eq : ∀ i, EqOn (track i) (stem i) (Icc 0 1)
  /-- It does not stand. -/
  track_regular : ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, pathVelocity (track i) t ≠ 0
  /-- It has no double points after its start. -/
  track_injOn : ∀ i, InjOn (track i) (Ioc (0 : ℝ) 1)
  /-- Between its ends it is in the cut surface. -/
  track_mem : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, track i t ∈ cutDomain z a
  /-- Beyond the far distance it only moves inward. -/
  track_inward : ∀ i, ∀ u ∈ Ioo (0 : ℝ) 1, far ≤ ‖draw (track i u)‖ →
    ∀ t ∈ Ioo 0 u, ‖draw (track i u)‖ < ‖draw (track i t)‖
  /-- It starts at infinity. -/
  track_far : ∀ i, Tendsto (fun t => ‖draw (track i t)‖) (𝓝[>] 0) atTop
  /-- It ends at the point of the circle. -/
  track_one : ∀ i, track i 1 = a i (Circle.exp (β i))
  /-- It arrives along the circle. -/
  track_end : ∀ i, ∃ l : ℝ, l ≠ 0 ∧
    pathVelocity (track i) 1 = (l : ℂ) * velocity (a i) (Circle.exp (β i))
  /-- It arrives from the left side. -/
  track_side : ∀ i, ∀ᶠ t in 𝓝[<] (1 : ℝ), track i t ∈ sideSet (sideA i) ∧
    radius (sideA i) < ‖sideMap (sideA i) (track i t) - centre (sideA i)‖

end FloerTheory.AbsoluteGrading
