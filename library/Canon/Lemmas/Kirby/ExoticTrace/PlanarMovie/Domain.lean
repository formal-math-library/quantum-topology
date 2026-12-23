/-
Planar surfaces with boundary on a level of `ℝ³ × ℝ`, parametrised by holed round discs.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Planar surfaces below a level

A holed disc is the closed unit disc of the plane without `m` open round discs, whose closures
are disjoint and lie inside it.  A planar surface below the level `1 / 2` is the image of a holed
disc under an embedding `z ↦ (f z, h z)` in `ℝ³ × ℝ` whose height `h` is positive, is `1 / 2`
exactly on the boundary circles and increases strictly towards them.  Its boundary circles are run
as the boundary of the disc: the outer one counterclockwise, the inner ones clockwise.

## Main definitions

* `Kirby.ExoticTrace.roundHoledDisc`, `Kirby.ExoticTrace.IsRoundHoledDisc`: the holed disc.
* `Kirby.ExoticTrace.holeCircle`: the boundary circles.
* `Kirby.ExoticTrace.IsPlanarEmbedding`: a planar surface below the level `1 / 2`.
* `Kirby.ExoticTrace.IsPlanarMorse`: one whose height is a Morse function with distinct critical
  values.
-/

open Set Metric
open scoped ContDiff

noncomputable section

namespace Kirby.ExoticTrace

variable {m : ℕ}

/-- The closed unit disc of the plane without the open discs of centres `c j` and radii `r j`. -/
def roundHoledDisc (c : Fin m → ℂ) (r : Fin m → ℝ) : Set ℂ :=
  closedBall 0 1 \ ⋃ j, ball (c j) (r j)

/-- The discs of centres `c j` and radii `r j` are holes of the unit disc: their closures are
disjoint and lie in the open unit disc. -/
structure IsRoundHoledDisc (c : Fin m → ℂ) (r : Fin m → ℝ) : Prop where
  /-- The radii are positive. -/
  pos : ∀ j, 0 < r j
  /-- The closed discs lie in the open unit disc. -/
  subset : ∀ j, closedBall (c j) (r j) ⊆ ball 0 1
  /-- The closed discs are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))

/-- A holed disc is compact. -/
theorem isCompact_roundHoledDisc (c : Fin m → ℂ) (r : Fin m → ℝ) :
    IsCompact (roundHoledDisc c r) :=
  (isCompact_closedBall _ _).diff (isOpen_iUnion fun _ => isOpen_ball)

/-- The boundary circles of a holed disc, run as its boundary: first the unit circle,
counterclockwise, then the circles of the holes, clockwise. -/
def holeCircle (c : Fin m → ℂ) (r : Fin m → ℝ) : Fin (m + 1) → ℝ → ℂ :=
  Fin.cons (fun t => Complex.exp (t * Complex.I))
    fun j t => c j + r j * Complex.exp (-(t * Complex.I))

/-- The map `z ↦ (f z, h z)` embeds the holed disc in `ℝ³ × ℝ` as a surface below the level
`1 / 2` which reaches this level exactly in its boundary circles, transversely. -/
structure IsPlanarEmbedding (c : Fin m → ℂ) (r : Fin m → ℝ)
    (f : ℂ → EuclideanSpace ℝ (Fin 3)) (h : ℂ → ℝ) : Prop where
  /-- The holes are holes of the unit disc. -/
  holed : IsRoundHoledDisc c r
  /-- The map to space is smooth. -/
  contDiff_map : ContDiff ℝ ∞ f
  /-- The height is smooth. -/
  contDiff_height : ContDiff ℝ ∞ h
  /-- The map to space and height is injective on the holed disc. -/
  injOn : InjOn (fun z => (f z, h z)) (roundHoledDisc c r)
  /-- The map to space and height is immersive on the holed disc. -/
  injective_fderiv : ∀ z ∈ roundHoledDisc c r,
    Function.Injective (fderiv ℝ (fun z => (f z, h z)) z)
  /-- The boundary circles lie at the height `1 / 2`. -/
  apply_holeCircle : ∀ l t, h (holeCircle c r l t) = 1 / 2
  /-- The heights of the holed disc are positive. -/
  height_pos : ∀ z ∈ roundHoledDisc c r, 0 < h z
  /-- The heights off the boundary circles are below `1 / 2`. -/
  lt_half : ∀ z ∈ ball (0 : ℂ) 1 \ ⋃ j, closedBall (c j) (r j), h z < 1 / 2
  /-- The height increases outwards at the unit circle. -/
  outward_zero : ∀ z ∈ sphere (0 : ℂ) 1, 0 < fderiv ℝ h z z
  /-- The height increases into every hole at its circle. -/
  outward_succ : ∀ j, ∀ z ∈ sphere (c j) (r j), fderiv ℝ h z (z - c j) < 0

/-- A planar surface below the level `1 / 2` whose height is a Morse function with distinct
critical values. -/
structure IsPlanarMorse (c : Fin m → ℂ) (r : Fin m → ℝ)
    (f : ℂ → EuclideanSpace ℝ (Fin 3)) (h : ℂ → ℝ) : Prop
    extends IsPlanarEmbedding c r f h where
  /-- The critical points of the height are non-degenerate. -/
  nondegenerate : ∀ z ∈ roundHoledDisc c r, fderiv ℝ h z = 0 →
    Function.Injective (fderiv ℝ (fderiv ℝ h) z)
  /-- Different critical points have different heights. -/
  injOn_critical : ∀ z ∈ roundHoledDisc c r, ∀ w ∈ roundHoledDisc c r, fderiv ℝ h z = 0 →
    fderiv ℝ h w = 0 → h z = h w → z = w

end Kirby.ExoticTrace
