/-
The crossings of the tube of a handle slide with the spheres of the cut.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.SlideDrawing
import Canon.Lemmas.FurtherNotions.KirbyValue.ShellBox

/-!
# The crossings of the tube of a handle slide

The tube round the component over which another one slides crosses the spheres of the cut radially.
These crossings are finitely many, and they are listed in the order in which the component runs
through them.

## Main definitions

* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.IsCrossing`: one crossing.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings`: all of them.
-/

open Set Function Filter Topology RibbonGraphB FurtherNotions.KirbySlide
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide

variable {s t : ℕ} {V : OneHandlebody s t} (S : V.StraightSlide)

/-- **A crossing of the tube with a sphere of the cut.**  Between the parameters `l` and `u` the
tube runs radially, out of the foot `φ f` and with the distance `R` from its centre.  The place `y`
of the tube is the place `p + w * (y - 3 / 4)` of the leg. -/
structure IsCrossing (φ : AttachingMap) (f : Bool) (p w l u : ℝ) (R : ℝ × ℝ × ℝ → ℝ) : Prop where
  mem_feet : φ ∈ V.region.feet
  lt : l < u
  lower_mem : l ∈ Ioo (63 / 500 : ℝ) (437 / 500)
  upper_mem : u ∈ Ioo (63 / 500 : ℝ) (437 / 500)
  place_mem : ∀ y ∈ Icc (0 : ℝ) 1, p + w * (y - 3 / 4) ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  mem_trace : ∀ᶠ q in 𝓝ˢ ({(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc l u), ContDiffAt ℝ ∞ R q ∧
    R q ∈ Ioo (1 / 2 : ℝ) 2 ∧ φ f (mirror f (R q • boxDirection (V.legSide φ)
      (1 / 2 + q.1 / 4, p + w * (q.2.1 - 3 / 4)))) ∈ V.region.trace {S.tube q}
  deriv_pos : ∀ y ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc l u, 0 < fderiv ℝ R (0, y, x) (0, 0, 1)
  lower_lt : ∀ y ∈ Icc (0 : ℝ) 1, R (0, y, l) < cutRadius (fun _ => S.radius) φ f
  lt_upper : ∀ y ∈ Icc (0 : ℝ) 1, cutRadius (fun _ => S.radius) φ f < R (0, y, u)

/-- The crossings of the tube with the spheres of the cut. -/
structure Crossings where
  /-- The number of crossings. -/
  count : ℕ
  /-- The handles. -/
  handle : Fin count → AttachingMap
  /-- The foot out of which the tube runs. -/
  foot : Fin count → Bool
  /-- The place of the core. -/
  place : Fin count → ℝ
  /-- The width of the tube. -/
  width : Fin count → ℝ
  /-- The parameter before the crossing. -/
  lower : Fin count → ℝ
  /-- The parameter behind the crossing. -/
  upper : Fin count → ℝ
  /-- The distance from the centre of the foot. -/
  dist : Fin count → ℝ × ℝ × ℝ → ℝ
  isCrossing : ∀ i, S.IsCrossing (handle i) (foot i) (place i) (width i) (lower i) (upper i)
    (dist i)
  upper_lt : ∀ i j, i < j → upper i < lower j
  exists_mem : ∀ y ∈ Icc (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) 1,
    S.tube (0, y, x) ∈ V.region.pages {S.radius} → ∃ i, x ∈ Ioo (lower i) (upper i)

end FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide

end
