/-
Model tubes of winding links.
-/
import Canon.Knot.Stereographic
import Canon.Knot.Tube
import Canon.Lemmas.Lasagna.CableBraid.Slide.Winding
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Model tubes

A model tube of a winding link of width `ε` has for coordinates of the disc small offsets of the
radius and of the height, seen in the sphere.  Along the real axis of the disc its parallels lie
beside each other in the plane of projection, and the vector `I` of the disc is there the vertical
unit vector, so its cables are vertically framed parallels of the winding link.  The offsets are
bounded, so the formula serves on the whole disc bundle.

## Main definitions and results

* `Lasagna.CableBraid.Winding.tubeOffset`, `Lasagna.CableBraid.Winding.tubePoint`;
* `Lasagna.CableBraid.Winding.IsModelTube`;
* `Lasagna.CableBraid.Winding.hasDerivAt_tubePoint`: the vertical unit vector.
-/

open scoped Manifold ContDiff
open Metric Braid.ClosedBraid

noncomputable section

namespace Lasagna.CableBraid.Winding

variable {n : ℕ} (W : Winding n)

/-- The offset of a point of the disc at width `ε`: its real part radial, its imaginary part
vertical. -/
def tubeOffset (ε : ℝ) (z : ℂ) : ℂ := ⟨ε * Real.arctan z.re, ε * Real.arctan (z.im / ε)⟩

/-- The point of space with coordinate `z` of the disc beside the point `t` of a component. -/
def tubePoint (ε : ℝ) (i : Fin n) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  cyl (W.radius i p.1 + (tubeOffset ε p.2).re, W.height i p.1 + (tubeOffset ε p.2).im)
    (W.turns i * p.1)

/-- The tube is the model tube of width `ε` of the winding link, seen in the sphere. -/
def IsModelTube {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (ε : ℝ)
    (T : Knot.Tube L) : Prop :=
  0 < ε ∧ ∀ i p, T i p = Knot.stereoInv (W.tubePoint ε i p)

theorem tubeOffset_zero (ε : ℝ) : tubeOffset ε 0 = 0 := by simp [tubeOffset, Complex.ext_iff]

theorem tubePoint_zero (ε : ℝ) (i : Fin n) (t : ℝ) : W.tubePoint ε i (t, 0) = W.curve i t := by
  simp [tubePoint, tubeOffset_zero, curve]

/-- The vertical vector at the real points of the disc is the unit one. -/
theorem hasDerivAt_tubePoint {ε : ℝ} (hε : ε ≠ 0) (i : Fin n) (t x : ℝ) :
    HasDerivAt (fun y : ℝ => W.tubePoint ε i (t, ⟨x, y⟩)) (EuclideanSpace.single 2 1) 0 := by
  have e : (fun y : ℝ => W.tubePoint ε i (t, ⟨x, y⟩)) = fun y : ℝ =>
      W.tubePoint ε i (t, ⟨x, 0⟩) + (ε * Real.arctan (y / ε)) • EuclideanSpace.single 2 1 := by
    funext y
    ext j
    fin_cases j <;> simp [tubePoint, tubeOffset, cyl]
  have h : HasDerivAt (fun y : ℝ => ε * Real.arctan (y / ε)) 1 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).div_const ε).arctan
    simpa [hε] using h1.const_mul ε
  rw [e]
  simpa using (h.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add
    (W.tubePoint ε i (t, ⟨x, 0⟩))

end Lasagna.CableBraid.Winding

end
