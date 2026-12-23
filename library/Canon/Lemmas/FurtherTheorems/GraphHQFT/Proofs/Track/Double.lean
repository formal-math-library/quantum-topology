/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.RimDouble

/-!
# The copies of the page of a coupon in its double

The double of the standard segment consists of two copies of the rectangle of a coupon less the
holes of its slots, glued along the outer sides.

## Main definitions

* `FurtherTheorems.GraphHQFT.pageEquiv`: the closed segment is the rectangle less the holes.
* `FurtherTheorems.GraphHQFT.doublePoint`: the points of the double over points of the copies.

## Main results

* `FurtherTheorems.GraphHQFT.doublePoint_stdFace`: the triangles of the copies.
-/

open Set Function FieldTheoryResults.CutExterior
open DefectTQFT.SurgeryHQFT.OpenBook
open FieldTheoryResults.PinchCollar (Segment)

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {r : ℕ} (hr : 0 < r)

/-- The closed segment is the rectangle of a coupon less the holes. -/
def pageEquiv : {x : page r // (wholeSegment hr).gauge ((wholeSegment hr).coord x) ≤ 1} ≃
    couponPage r :=
  .ofBijective (segmentPlace hr) ⟨fun _ _ h => segmentPlace_injective hr (congrArg Subtype.val h),
    fun ⟨_, hz⟩ => by
      obtain ⟨i, q, hq⟩ := exists_stdFace_eq hr hz
      exact ⟨stdClosed hr i q, Subtype.ext hq⟩⟩

/-- **The point of the double over a point of a copy of the page**, below the coupon (`true`) or
above it. -/
def doublePoint (b : Bool) (z : couponPage r) : (wholeSegment hr).DoublePoint :=
  (wholeSegment hr).sheet (!b) ((pageEquiv hr).symm z)

theorem doublePoint_segmentPlace (b : Bool)
    (x : {x : page r // (wholeSegment hr).gauge ((wholeSegment hr).coord x) ≤ 1}) :
    doublePoint hr b (segmentPlace hr x) = (wholeSegment hr).sheet (!b) x :=
  congrArg _ ((pageEquiv hr).symm_apply_apply x)

/-- The triangles of the copies. -/
theorem doublePoint_stdFace (b : Bool) (j : Fin r) (m : Fin 4) (q : stdSimplex ℝ (Fin 3)) :
    doublePoint hr b (stdFace hr (cellTriangle j m) q) =
      (wholeSegment hr).doubleTri [] (cellPlace hr j m, !b) q := by
  rw [← segmentPlace_stdClosed, doublePoint_segmentPlace, ← cellStd_cellKind hr]
  rfl

end FurtherTheorems.GraphHQFT

end
