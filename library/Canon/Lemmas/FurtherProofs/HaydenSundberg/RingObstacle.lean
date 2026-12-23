/-
Triangle tests with flat circles as the obstacles.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.SupportedRun
import Canon.Lemmas.FurtherProofs.HaydenSundberg.FlatSite

/-!
# Flat circles as obstacles

A triangle with integer vertices misses a horizontal circle with integer centre and radius if a
coordinate separates it from the circle or if its vertices lie over or under the open disc.  So
checked runs of polygons whose triangles pass this test avoid the circles of flat sites.

## Main definitions and results

* `FurtherProofs.HaydenSundberg.offRing`: the test.
* `FurtherProofs.HaydenSundberg.triangle_subset_compl_of_offRing`
-/

open Set Knot Knot.PolygonChain PolyLink

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The three points are on one side of the box of the circle with centre `c` and radius `r`, or
over or under its open disc. -/
def offRing (c : Point) (r : ℤ) (A B C : Point) : Bool :=
  let l := [A, B, C]
  l.all (fun p => p.1 < c.1 - r) || l.all (fun p => c.1 + r < p.1) ||
    l.all (fun p => p.2.1 < c.2.1 - r) || l.all (fun p => c.2.1 + r < p.2.1) ||
    l.all (fun p => p.2.2 < c.2.2) || l.all (fun p => c.2.2 < p.2.2) ||
    l.all fun p => (p.1 - c.1) ^ 2 + (p.2.1 - c.2.1) ^ 2 < r ^ 2

/-- A triangle lies in every convex set that contains its vertices. -/
theorem triangle_subset_of_convex {S : Set E3} (hS : Convex ℝ S) {A B C : E3} (hA : A ∈ S)
    (hB : B ∈ S) (hC : C ∈ S) : triangle A B C ⊆ S := by
  rintro _ ⟨a, b, c, ha, hb, hc, h, rfl⟩
  have := hS.sum_mem (t := Finset.univ) (w := ![a, b, c]) (z := ![A, B, C])
    (fun i _ => by fin_cases i <;> assumption) (by simpa [Fin.sum_univ_three] using h)
    fun i _ => by fin_cases i <;> assumption
  simpa [Fin.sum_univ_three] using this

/-- The open cylinders over horizontal discs are convex. -/
theorem convex_discCylinder (p q r : ℝ) :
    Convex ℝ {x : E3 | (x 0 - p) ^ 2 + (x 1 - q) ^ 2 < r} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  obtain rfl : b = 1 - a := by linarith
  rcases ha.eq_or_lt with rfl | ha
  · simpa using hy
  · nlinarith [mul_lt_mul_of_pos_left hx ha, mul_le_mul_of_nonneg_left hy.le hb,
      mul_nonneg (mul_nonneg ha.le hb) (sq_nonneg (x 0 - y 0)),
      mul_nonneg (mul_nonneg ha.le hb) (sq_nonneg (x 1 - y 1))]

/-- **A triangle that passes the test misses the circle.** -/
theorem triangle_subset_compl_of_offRing {c : Point} {r : ℤ} (hr : 0 < r) {A B C : Point}
    (h : offRing c r A B C) (t : ℝ) : triangle (point 1 A) (point 1 B) (point 1 C) ⊆
      (flatSite ![c.1, c.2.1, c.2.2] ![r, r, t] '' twistCircle)ᶜ := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have key : ∀ S : Set E3, Convex ℝ S → point 1 A ∈ S → point 1 B ∈ S → point 1 C ∈ S →
      (∀ w : ℂ, ‖w‖ = 1 → !₂[c.1 + r * w.re, c.2.1 + r * w.im, (c.2.2 : ℝ)] ∉ S) →
      triangle (point 1 A) (point 1 B) (point 1 C) ⊆
        (flatSite ![c.1, c.2.1, c.2.2] ![r, r, t] '' twistCircle)ᶜ := by
    rintro S hS hA hB hC hw x hx ⟨p, ⟨hp, hp'⟩, rfl⟩
    refine hw p.1 hp ?_
    simpa [flatSite, hp'] using triangle_subset_of_convex hS hA hB hC hx
  have hlin : ∀ k : Fin 3, IsLinearMap ℝ fun x : E3 => x k := fun k =>
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hw : ∀ w : ℂ, ‖w‖ = 1 → (-r ≤ r * w.re ∧ r * w.re ≤ r) ∧ -r ≤ r * w.im ∧ r * w.im ≤ r := by
    intro w h
    have h₁ := abs_le.1 (h ▸ w.abs_re_le_norm)
    have h₂ := abs_le.1 (h ▸ w.abs_im_le_norm)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  simp only [offRing, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with (((((⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩) | ⟨hA, hB, hC⟩) | ⟨hA, hB, hC⟩) |
    ⟨hA, hB, hC⟩) | ⟨hA, hB, hC⟩) | ⟨hA, hB, hC⟩
  · refine key {x | x 0 < c.1 - r} (convex_halfSpace_lt (hlin 0) _) ?_ ?_ ?_ fun w h => ?_
    on_goal 4 => simpa using by linarith [hw w h]
    all_goals simp only [mem_ofPred_eq, point_zero, one_mul]; exact_mod_cast ‹_›
  · refine key {x | c.1 + r < x 0} (convex_halfSpace_gt (hlin 0) _) ?_ ?_ ?_ fun w h => ?_
    on_goal 4 => simpa using by linarith [hw w h]
    all_goals simp only [mem_ofPred_eq, point_zero, one_mul]; exact_mod_cast ‹_›
  · refine key {x | x 1 < c.2.1 - r} (convex_halfSpace_lt (hlin 1) _) ?_ ?_ ?_ fun w h => ?_
    on_goal 4 => simpa using by linarith [hw w h]
    all_goals simp only [mem_ofPred_eq, point_one, one_mul]; exact_mod_cast ‹_›
  · refine key {x | c.2.1 + r < x 1} (convex_halfSpace_gt (hlin 1) _) ?_ ?_ ?_ fun w h => ?_
    on_goal 4 => simpa using by linarith [hw w h]
    all_goals simp only [mem_ofPred_eq, point_one, one_mul]; exact_mod_cast ‹_›
  · refine key {x | x 2 < c.2.2} (convex_halfSpace_lt (hlin 2) _) ?_ ?_ ?_ fun w h => by simp
    all_goals simp only [mem_ofPred_eq, point_two, one_mul]; exact_mod_cast ‹_›
  · refine key {x | c.2.2 < x 2} (convex_halfSpace_gt (hlin 2) _) ?_ ?_ ?_ fun w h => by simp
    all_goals simp only [mem_ofPred_eq, point_two, one_mul]; exact_mod_cast ‹_›
  · refine key _ (convex_discCylinder c.1 c.2.1 (r ^ 2)) ?_ ?_ ?_ fun w h => ?_
    on_goal 4 =>
      have h' : w.re ^ 2 + w.im ^ 2 = 1 := by
        rw [← one_pow 2, ← h, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      simp [mul_pow, ← mul_add, h']
    all_goals simp only [mem_ofPred_eq, point_zero, point_one, one_mul]; exact_mod_cast ‹_›

end FurtherProofs.HaydenSundberg

end
