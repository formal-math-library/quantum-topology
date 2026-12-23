/-
The derivatives of a function along lines.
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Derivatives along lines

The derivatives of all orders of a smooth function along a line are values of its iterated
derivatives.  So they depend smoothly on the line.

## Main results

* `FurtherProofs.InstantonKnot.iteratedDeriv_line`: the derivatives along a line.
* `FurtherProofs.InstantonKnot.contDiff_iteratedFDeriv_line`: smooth families of lines.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : X → Y} {m : ℕ}

/-- **The derivatives along a line.** -/
theorem iteratedDeriv_line (hf : ContDiff ℝ m f) (x u : X) (s : ℝ) :
    iteratedDeriv m (fun s : ℝ => f (x + s • u)) s =
      iteratedFDeriv ℝ m f (x + s • u) fun _ => u := by
  have h := (ContinuousLinearMap.toSpanSingleton ℝ u).iteratedFDeriv_comp_right
    (f := fun y => f (x + y)) (hf.comp (contDiff_const.add contDiff_id)) s le_rfl
  rw [iteratedFDeriv_comp_add_left] at h
  rw [iteratedDeriv_eq_iteratedFDeriv]
  refine (congrArg (· fun _ => 1) h).trans ?_
  simp

/-- The derivatives along the lines of a smooth family are smooth. -/
theorem contDiff_iteratedFDeriv_line (hf : ContDiff ℝ ∞ f) {z u : Z → X} (hz : ContDiff ℝ ∞ z)
    (hu : ContDiff ℝ ∞ u) (m : ℕ) :
    ContDiff ℝ ∞ fun x => iteratedFDeriv ℝ m f (z x) fun _ => u x :=
  ((ContinuousLinearMap.id ℝ (X [×m]→L[ℝ] Y)).analyticOnNhd_uncurry_of_multilinear
    (s := univ)).contDiff.comp (((hf.iteratedFDeriv_right (m := ∞) (mod_cast le_top)).comp
      hz).prodMk (contDiff_pi.2 fun _ => hu))

end FurtherProofs.InstantonKnot
