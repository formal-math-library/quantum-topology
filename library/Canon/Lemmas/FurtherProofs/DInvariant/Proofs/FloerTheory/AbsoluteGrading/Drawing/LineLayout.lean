import Canon.Lemmas.FloerTheory.GradingAgreement.DualSpan
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.CutDrawing

/-!
# Layouts on a line

In a layout the discs of a drawing are centred on the real line: those of the left sides from
left to right in the order of the circles, then those of the right sides in the opposite order, so
that the dual circles are nested arcs in the upper half plane, each joining the two discs of its
partner.  The fundamental group of the surface less the basepoint can be read from a layout: the
lassos from above to the discs and the dual circles give its standard generators.

## Main definitions

* `FloerTheory.AbsoluteGrading.LineLayout z D a b stem β`: a layout.
-/

noncomputable section

open Set Filter FloerAnalysis FloerAnalysis.IND HeegaardFloer HeegaardFloer.CurveFamily

open FloerTheory.GradingAgreement (IsDualPair)

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ}

/-- **A layout on a line** of the surface cut along the circles `a`, with the dual circles `b`:
a drawing, with no condition on a section, whose discs lie in order on the real line and in which
the dual circles are drawn above it. -/
structure LineLayout (z : S) (D : Set S) (a b : Fin n → Circle → S) (stem : Fin n → ℝ → S)
    (β : Fin n → ℝ) extends CutDrawing z D a (fun _ => 1) stem β where
  /-- The circles form an attaching family. -/
  circle_attaching : IsAttachingFamily a z
  /-- So do the dual circles. -/
  dual_attaching : IsAttachingFamily b z
  /-- The two families are dual. -/
  isDualPair : IsDualPair a b
  /-- Partners cross positively. -/
  intersection_eq_one : ∀ i, algebraicIntersection (a i) (b i) = 1
  /-- The centres are real. -/
  centre_im : ∀ q, (centre q).im = 0
  /-- The discs of the left sides go to the right in the order of the circles. -/
  centre_sideA_lt : ∀ i j, i < j →
    (centre (sideA i)).re + radius (sideA i) < (centre (sideA j)).re - radius (sideA j)
  /-- Those of the right sides go to the left. -/
  centre_sideB_lt : ∀ i j, i < j →
    (centre (sideB j)).re + radius (sideB j) < (centre (sideB i)).re - radius (sideB i)
  /-- All of the first are left of all of the second. -/
  centre_sideA_lt_sideB : ∀ i j,
    (centre (sideA i)).re + radius (sideA i) < (centre (sideB j)).re - radius (sideB j)
  /-- The drawing is smooth. -/
  draw_smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ draw (cutDomain z a)
  /-- The basepoint goes to infinity. -/
  tendsto_draw : Tendsto (fun x => ‖draw x‖) (𝓝[≠] z) atTop
  /-- The dual circles are drawn above the line. -/
  dual_upper : ∀ i, ∀ x ∈ range (b i), x ∈ cutDomain z a → 0 < (draw x).im
  /-- They cross their partners above the line on both sides. -/
  dual_side_upper : ∀ i, ∀ x ∈ range (a i) ∩ range (b i),
    0 < (sideMap (sideA i) x).im ∧ 0 < (sideMap (sideB i) x).im

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
