/-
Foldings of circles: heights, and the folding of a circle to a segment.
-/
import Canon.Lemmas.Links2.RectangleSurface.Segment
import Canon.Published2.RectangleSurface

/-!
# Foldings of circles

Points that are folded together have the same height.  A circle of length one is folded to a segment
by the distance from one of its points.

## Main definitions and results

* `Published2.RectangleSurface.CircleFolding.height_pow`: the contour function seen from an arc
  further along the circle.
* `Published2.RectangleSurface.normFolding`: the folding to a segment.
* `Published2.RectangleSurface.CircleFolding.folds_of_add_eq_one`: the points that are folded
  together by it.
-/

noncomputable section

namespace Published2.RectangleSurface

open Set

variable {D : Type*} {π : Equiv.Perm D} {a : D → ℝ}

/-- The contour function seen from an arc further along the circle. -/
theorem CircleFolding.height_pow (h : CircleFolding π a) (d : D) (n : ℕ) (t : ℝ) :
    h.height ((π ^ n) d) t = h.height d (∑ k ∈ Finset.range n, a ((π ^ k) d) + t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, h.height_perm, ih, Finset.sum_range_succ, add_assoc]

/-- Points that are folded together have the same height. -/
theorem CircleFolding.height_eq_of_folds {h : CircleFolding π a} {d e : D} {s t : ℝ}
    (hst : h.Folds d s e t) : h.height d s = h.height e t := by
  obtain ⟨n, rfl, hst⟩ := hst
  exact hst.1.trans (h.height_pow d n t).symm

/-- The distance from a point of a circle of length one is a folding of this circle. -/
def normFolding [Fintype D] (c : D → ℝ) (hπ : ∀ d e, π.SameCycle d e) (ha : ∑ d, a d = 1)
    (hc : ∀ d, ((c (π d) : ℝ) : UnitAddCircle) = (a d + c d : ℝ)) : CircleFolding π a where
  height d t := ‖((t + c d : ℝ) : UnitAddCircle)‖
  height_perm d t := by
    rw [AddCircle.coe_add, hc, ← AddCircle.coe_add]
    ring_nf
  isContour d := by
    have h : circleLength π a d = 1 := by
      rw [circleLength, show {e | π.SameCycle d e} = univ from eq_univ_of_forall (hπ d),
        finsum_mem_univ, finsum_eq_sum_of_fintype, ha]
    rw [h]
    exact ⟨_, UnitAddCircle.isContour_norm_add (c d), fun t => by rw [AddCircle.coe_add]⟩

/-- If the contour function is the distance from a point of a circle of length one, points at the
same distance on the two sides are folded together. -/
theorem CircleFolding.folds_of_add_eq_one {h : CircleFolding π a} {d e : D} {c s t : ℝ} (n : ℕ)
    (he : e = (π ^ n) d) (hd : ∀ r, h.height d r = ‖((r + c : ℝ) : UnitAddCircle)‖)
    (hs : s + c ∈ Icc 0 1)
    (hst : s + c + (∑ k ∈ Finset.range n, a ((π ^ k) d) + t + c) = 1) : h.Folds d s e t := by
  refine ⟨n, he, ?_⟩
  have h1 := UnitAddCircle.treeSetoid_norm hs
  rw [show 1 - (s + c) = ∑ k ∈ Finset.range n, a ((π ^ k) d) + t + c by linarith] at h1
  refine ⟨by simpa only [hd] using h1.1, fun r hr => ?_⟩
  rw [hd, hd]
  refine h1.2 (r + c) ?_
  rw [← image_add_const_uIcc]
  exact mem_image_of_mem _ hr

end Published2.RectangleSurface
