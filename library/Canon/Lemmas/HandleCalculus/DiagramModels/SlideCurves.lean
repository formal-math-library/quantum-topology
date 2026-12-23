/-
The curves of a handle slide on the standard surface of genus two.
-/
import Canon.Lemmas.Surface.StandardHole
import Canon.Lemmas.Surface.StandardModel
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Curves of a handle slide

The disc with two holes is put into the upper sheet of the standard surface of genus two: the
point `v` goes over `w / √(1 + ‖w‖²)` with `w = 13/10 (v - 1/2)`.  The three colours are circles
of slightly different radii about `0` and `1`, and the slid curve is the outer circle.

* `HandleCalculus.DiagramModels.pantsSheet`: the map of the plane to the surface.
* `HandleCalculus.DiagramModels.slideCurve`, `HandleCalculus.DiagramModels.slidCurve`: the curves
  before and after the slide.
-/

noncomputable section

namespace HandleCalculus.DiagramModels

open Surface Surface.StandardModel

/-- The point of the unit disc under a point of the disc with two holes. -/
def pantsPoint (v : ℂ) : ℂ :=
  (13 / 10 : ℂ) * (v - 1 / 2) / √(1 + Complex.normSq ((13 / 10 : ℂ) * (v - 1 / 2)))

/-- The point of the upper sheet over `pantsPoint v`; a point of the rim where there is none. -/
def pantsSheet (v : ℂ) : standard 2 :=
  if h : 0 ≤ profile 2 (pantsPoint v).re (pantsPoint v).im then
    ⟨!₂[(pantsPoint v).re, (pantsPoint v).im, √(profile 2 (pantsPoint v).re (pantsPoint v).im)],
      Real.sq_sqrt h⟩
  else holeLoop 2 0 1

/-- The `i`-th curve of colour `c`: the image of the circle of radius `1/4 + c/100` about `i`. -/
def slideCurve (c : Fin 3) (i : Fin 2) (u : Circle) : standard 2 :=
  pantsSheet ((i : ℕ) + (1 / 4 + (c : ℕ) / 100 : ℝ) * (u : ℂ))

/-- The curves after the curve `0` of colour `0` is slid over the curve `1`: it becomes the image
of the outer circle of the disc with two holes. -/
def slidCurve (c : Fin 3) (i : Fin 2) (u : Circle) : standard 2 :=
  if c = 0 ∧ i = 0 then pantsSheet (3 * (u : ℂ)) else slideCurve c i u

end HandleCalculus.DiagramModels
