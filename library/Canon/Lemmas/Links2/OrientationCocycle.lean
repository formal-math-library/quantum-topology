/-
The orientation cocycle of the real projective line through determinants.
-/
import Canon.Lemmas.Links2.ProjectiveOrder
import Canon.Published2.OrientationCocycle
import Mathlib.Data.Sign.Basic

/-!
# The orientation cocycle through determinants

## Main result

* `Published2.orientationCocycle_mk`: the orientation cocycle is the sign of the product of the
  three determinants of representatives.
-/

open scoped LinearAlgebra.Projectivization
open Projectivization GarsideBaxter.Anosov

namespace Published2

/-- **The orientation cocycle by determinants.** -/
theorem orientationCocycle_mk {u v w : Fin 2 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    orientationCocycle (mk ℝ u hu) (mk ℝ v hv) (mk ℝ w hw) =
      SignType.sign (crossValue u v * crossValue v w * crossValue w u) := by
  have h : crossValue w v * crossValue v u * crossValue u w =
      -(crossValue u v * crossValue v w * crossValue w u) := by
    simp only [crossValue]
    ring
  rw [orientationCocycle, isInPositiveOrder_mk_iff, isInPositiveOrder_mk_iff, h, neg_pos]
  split_ifs with h1 h2
  · simp [sign_pos h1]
  · simp [sign_neg h2]
  · simp [le_antisymm (not_lt.1 h1) (not_lt.1 h2)]

end Published2
