/-
Hulls of integer points that miss the rings of the fused knot.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.HullCells
import Canon.Lemmas.FurtherProofs.HaydenSundberg.FusionPolygons
import Canon.Lemmas.FurtherProofs.HaydenSundberg.RingObstacle

/-!
# Hulls off the rings

The hull of integer points, in units of an eighth, misses a ring if a coordinate separates it from
the ring or if the points lie over or under the open disc of the ring.

## Main definitions and results

* `FurtherProofs.HaydenSundberg.hullOffRings`: the test.
* `FurtherProofs.HaydenSundberg.cellSet_subset_compl_ringSite`.
* `FurtherProofs.HaydenSundberg.triangle_eighth_subset_compl_ringSite`.
-/

open Set Knot Knot.PolygonChain PolyLink
open FarFloer.HaydenSundberg (cellSet isCompact_convex_cellSet point_mem_cellSet)

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A point in units of an eighth. -/
def eighths (p : Point) : Point := (8 * p.1, 8 * p.2.1, 8 * p.2.2)

theorem point_eighths (p : Point) : point (1 / 8) (eighths p) = point 1 p := by
  ext i
  fin_cases i <;> simp [point, eighths]

/-- The points are on one side of the box of the circle with centre `c` and radius `r`, or over or
under its open disc. -/
def hullOffRing (c : Point) (r : ℤ) (L : List Point) : Bool :=
  L.all (fun p => p.1 < c.1 - r) || L.all (fun p => c.1 + r < p.1) ||
    L.all (fun p => p.2.1 < c.2.1 - r) || L.all (fun p => c.2.1 + r < p.2.1) ||
    L.all (fun p => p.2.2 < c.2.2) || L.all (fun p => c.2.2 < p.2.2) ||
    L.all fun p => (p.1 - c.1) ^ 2 + (p.2.1 - c.2.1) ^ 2 < r ^ 2

/-- The points, in units of an eighth, have a hull that avoids the rings. -/
def hullOffRings (L : List Point) : Bool :=
  (List.finRange 4).all fun i => hullOffRing (eighths (ringCentre i)) (8 * ringRadius i) L

/-- **The hull of points that pass the test avoids the rings.** -/
theorem cellSet_subset_compl_ringSite {L : List Point} (h : hullOffRings L) :
    cellSet (1 / 8) L ⊆ (twistCircles ringSite)ᶜ := by
  rw [twistCircles, compl_iUnion]
  refine subset_iInter fun i => ?_
  have h' := List.all_eq_true.1 h i (List.mem_finRange i)
  have key : ∀ S : Set E3, Convex ℝ S → (∀ p ∈ L, point (1 / 8) p ∈ S) →
      (∀ w : ℂ, ‖w‖ = 1 → !₂[(ringCentre i).1 + ringRadius i * w.re,
        (ringCentre i).2.1 + ringRadius i * w.im, ((ringCentre i).2.2 : ℝ)] ∉ S) →
      cellSet (1 / 8) L ⊆ (ringSite i '' twistCircle)ᶜ := by
    rintro S hS hL hw x hx ⟨p, ⟨hp, hp'⟩, rfl⟩
    refine hw p.1 hp ?_
    have := convexHull_min (image_subset_iff.2 hL) hS hx
    simpa [ringSite, flatSite, hp'] using this
  have hr : (0 : ℝ) < ringRadius i := by
    fin_cases i <;> norm_num [ringRadius]
  generalize ringRadius i = r at *
  generalize ringCentre i = c at *
  have hlin : ∀ k : Fin 3, IsLinearMap ℝ fun x : E3 => x k := fun k =>
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hw : ∀ w : ℂ, ‖w‖ = 1 → (-r ≤ r * w.re ∧ r * w.re ≤ r) ∧ -r ≤ r * w.im ∧ r * w.im ≤ r := by
    intro w h
    have h₁ := abs_le.1 (h ▸ w.abs_re_le_norm)
    have h₂ := abs_le.1 (h ▸ w.abs_im_le_norm)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  simp only [hullOffRing, eighths, Bool.or_eq_true, List.all_eq_true] at h'
  rcases h' with (((((h' | h') | h') | h') | h') | h') | h'
  · refine key {x | x 0 < c.1 - r} (convex_halfSpace_lt (hlin 0) _) (fun p hp => ?_) fun w h => ?_
    on_goal 2 => simpa using by linarith [hw w h]
    have := of_decide_eq_true (h' p hp)
    rify at this
    simp only [mem_ofPred_eq, point_zero]
    linarith
  · refine key {x | c.1 + r < x 0} (convex_halfSpace_gt (hlin 0) _) (fun p hp => ?_) fun w h => ?_
    on_goal 2 => simpa using by linarith [hw w h]
    have := of_decide_eq_true (h' p hp)
    rify at this
    simp only [mem_ofPred_eq, point_zero]
    linarith
  · refine key {x | x 1 < c.2.1 - r} (convex_halfSpace_lt (hlin 1) _) (fun p hp => ?_) fun w h => ?_
    on_goal 2 => simpa using by linarith [hw w h]
    have := of_decide_eq_true (h' p hp)
    rify at this
    simp only [mem_ofPred_eq, point_one]
    linarith
  · refine key {x | c.2.1 + r < x 1} (convex_halfSpace_gt (hlin 1) _) (fun p hp => ?_) fun w h => ?_
    on_goal 2 => simpa using by linarith [hw w h]
    have := of_decide_eq_true (h' p hp)
    rify at this
    simp only [mem_ofPred_eq, point_one]
    linarith
  · refine key {x | x 2 < c.2.2} (convex_halfSpace_lt (hlin 2) _) (fun p hp => ?_)
      fun w h => by simp
    have := of_decide_eq_true (h' p hp)
    rify at this
    simp only [mem_ofPred_eq, point_two]
    linarith
  · refine key {x | c.2.2 < x 2} (convex_halfSpace_gt (hlin 2) _) (fun p hp => ?_)
      fun w h => by simp
    have := of_decide_eq_true (h' p hp)
    rify at this
    simp only [mem_ofPred_eq, point_two]
    linarith
  · refine key _ (convex_discCylinder c.1 c.2.1 (r ^ 2)) (fun p hp => ?_) fun w h => ?_
    on_goal 2 =>
      have h' : w.re ^ 2 + w.im ^ 2 = 1 := by
        rw [← one_pow 2, ← h, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      simp [mul_pow, ← mul_add, h']
    have := of_decide_eq_true (h' p hp)
    rify at this
    simp only [mem_ofPred_eq, point_zero, point_one]
    nlinarith

/-- A triangle whose vertices pass the test avoids the rings. -/
theorem triangle_eighth_subset_compl_ringSite {A B C : Point} (h : hullOffRings [A, B, C]) :
    triangle (point (1 / 8) A) (point (1 / 8) B) (point (1 / 8) C) ⊆ (twistCircles ringSite)ᶜ :=
  (triangle_subset_of_convex (isCompact_convex_cellSet _ _).2 (point_mem_cellSet _ (by simp))
    (point_mem_cellSet _ (by simp)) (point_mem_cellSet _ (by simp))).trans
      (cellSet_subset_compl_ringSite h)

end FurtherProofs.HaydenSundberg

end
