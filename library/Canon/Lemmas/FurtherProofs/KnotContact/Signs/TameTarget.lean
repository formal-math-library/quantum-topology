/-
Framed targets that do not see the scale of short covectors and of long ones.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.End

/-!
# Tame targets

The structure and the frames of a cobordism are those of the lower data where the covectors are short,
and those of the upper data where they are long.  So they look the same at all scales but for a compact
range, and the linearised equations of near discs are near each other at all points.

## Main definition

* `KnotContact.FramedTarget.IsTame T L`
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- The structure and the frames are smooth, that of the boundary spaces along `L`, and they do not see
the scale of covectors that are short, or long. -/
structure FramedTarget.IsTame (T : FramedTarget) (L : Set Phase) : Prop extends T.IsComplex where
  exists_boundary : ∃ B : Phase → (Fin 3 → ℝ) →L[ℝ] Phase,
    ContDiffOn ℝ ∞ B {x | x.2 ≠ 0} ∧ EqOn T.boundary B L ∧
      ∃ r > 0, ∀ (c : ℝ) (x : Phase), 0 < c → x.2 ≠ 0 →
        (‖x.2‖ < r ∧ c * ‖x.2‖ < r ∨ r⁻¹ < ‖x.2‖ ∧ r⁻¹ < c * ‖x.2‖) →
          (∀ v, T.acs (scaleFibre c x) (scaleFibre c v) = scaleFibre c (T.acs x v)) ∧
            (∀ ζ, T.frame (scaleFibre c x) ζ = scaleFibre c (T.frame x ζ)) ∧
              ∀ e, B (scaleFibre c x) e = scaleFibre c (B x e)

end KnotContact

end
