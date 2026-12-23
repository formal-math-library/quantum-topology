/-
Small charts at a crossing.
-/
import Canon.Bridge.Proofs.Sutured.Nice.ShrinkChart

/-!
# Small charts at a crossing

A crossing has charts onto the plane inside every neighbourhood, in which the curves are the axes.
A quadrant less a square at its corner is connected, and so is the part of the plane above the
finger.

## Main results

* `FurtherProofs.BorderedSlides.exists_crossingChart_subset`: small charts.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open Canon.Floer.Heegaard.Examples (E2)

noncomputable section

namespace FurtherProofs.BorderedSlides

/-- A quadrant less a square at its corner is connected. -/
theorem isPreconnected_openQuadrant_diff (q : Fin 4) :
    IsPreconnected (openQuadrant q \ {v | |v 0| ≤ 1 ∧ |v 1| ≤ 1}) := by
  have key : ∀ i : Fin 2, Convex ℝ (openQuadrant q ∩ {v : E2 | 1 < v i * quadrant q i}) := fun i =>
    (convex_openQuadrant q).inter (convex_halfSpace_gt
      ⟨fun x y => by simp [add_mul], fun r x => by simp [mul_assoc]⟩ 1)
  have habs : ∀ v ∈ openQuadrant q, ∀ i : Fin 2, |v i| = v i * quadrant q i := by
    intro v ⟨h0, h1⟩ i
    have hq : |quadrant q i| = 1 := by fin_cases q <;> fin_cases i <;> simp [quadrant]
    rw [← mul_one |v i|, ← hq, ← abs_mul]
    fin_cases i
    exacts [abs_of_pos h0, abs_of_pos h1]
  have he : openQuadrant q \ {v | |v 0| ≤ 1 ∧ |v 1| ≤ 1} =
      (openQuadrant q ∩ {v | 1 < v 0 * quadrant q 0}) ∪
        (openQuadrant q ∩ {v | 1 < v 1 * quadrant q 1}) := by
    ext v
    simp only [Set.mem_sdiff, mem_ofPred_eq, mem_union, mem_inter_iff, not_and_or, not_le,
      ← and_or_left]
    exact and_congr_right fun hv => by rw [habs v hv, habs v hv]
  have hm : (2 : ℝ) • quadrant q ∈ openQuadrant q ∧
      ∀ i : Fin 2, 1 < ((2 : ℝ) • quadrant q) i * quadrant q i := by
    constructor
    · constructor <;> fin_cases q <;> simp [quadrant]
    · intro i; fin_cases q <;> fin_cases i <;> simp [quadrant]
  rw [he]
  exact (key 0).isPreconnected.union _ ⟨hm.1, hm.2 0⟩ ⟨hm.1, hm.2 1⟩ (key 1).isPreconnected

/-- A connected set off the axes is in one quadrant. -/
theorem subset_openQuadrant {T : Set E2} (hT : IsPreconnected T)
    (h : ∀ v ∈ T, v 0 ≠ 0 ∧ v 1 ≠ 0) {q : Fin 4} {v : E2} (hv : v ∈ T) (hvq : v ∈ openQuadrant q) :
    T ⊆ openQuadrant q := by
  refine hT.subset_left_of_subset_union (isOpen_openQuadrant q)
    (isOpen_iUnion fun q' : {q' // q' ≠ q} => isOpen_openQuadrant (q' : Fin 4))
    (Set.disjoint_left.2 fun w hw hw' => ?_) (fun w hw => ?_) ⟨v, hv, hvq⟩
  · obtain ⟨⟨q', hq'⟩, h'⟩ := mem_iUnion.1 hw'
    exact hq' (eq_of_mem_openQuadrant h' hw)
  · obtain ⟨q', hq'⟩ := exists_mem_openQuadrant (h w hw).1 (h w hw).2
    by_cases he : q' = q
    · exact .inl (he ▸ hq')
    · exact .inr (mem_iUnion.2 ⟨⟨q', he⟩, hq'⟩)

/-- The part of the plane above the finger and the alpha line is connected. -/
theorem isPreconnected_above : IsPreconnected {v : E2 | 1 < v 1 ∧ fingerProfile (v 0) < v 1} := by
  have he : {v : E2 | 1 < v 1 ∧ fingerProfile (v 0) < v 1} =
      (fun p : ℝ × ℝ => !₂[p.1, max 1 (fingerProfile p.1) + p.2]) '' (univ ×ˢ Ioi 0) := by
    ext v
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(v 0, v 1 - max 1 (fingerProfile (v 0))), ⟨trivial, sub_pos.2 (max_lt h1 h2)⟩, ?_⟩
      ext i
      fin_cases i <;> simp
    · rintro ⟨⟨x, y⟩, ⟨-, hy⟩, rfl⟩
      have hy' : 0 < y := hy
      simp only [mem_ofPred_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val_zero]
      exact ⟨by linarith [le_max_left 1 (fingerProfile x)],
        by linarith [le_max_right 1 (fingerProfile x)]⟩
  rw [he]
  refine (isPreconnected_univ.prod isPreconnected_Ioi).image _ (Continuous.continuousOn ?_)
  have := continuous_fingerProfile
  fun_prop

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Canon.ManifoldOrientation (𝓡 2) S} {m k : ℕ} {H : CurveSystem S m k}

/-- **A crossing has small charts** onto the plane. -/
theorem exists_crossingChart_subset (hT : H.IsTransverse o) {p : S} (hp : p ∈ H.crossings)
    {V : Set S} (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ c : H.CrossingChart o p, c.chart.source ⊆ V := by
  obtain ⟨c⟩ := hT p hp
  have hs : ∀ {z}, z ∈ (c.chart.restr V).source ↔ z ∈ c.chart.source ∧ z ∈ V := fun {z} => by
    rw [c.chart.restr_source, hV.interior_eq, mem_inter_iff]
  obtain ⟨d, hd⟩ := exists_crossingChart (H := H) (o := o) (c := c.chart.restr V) (p := p)
    ⟨restr_mem_maximalAtlas _ c.isPositive.1 hV, fun z hz => c.isPositive.2 z (hs.1 hz).1⟩
    (hs.2 ⟨c.mem_source, hpV⟩) c.apply_eq_zero
    ((c.chart.open_source.eventually_mem c.mem_source).mono fun z hz => c.alpha_iff z hz)
    ((c.chart.open_source.eventually_mem c.mem_source).mono fun z hz => c.beta_iff z hz)
  exact ⟨d, fun z hz => (hs.1 (hd z hz).1).2⟩

end FurtherProofs.BorderedSlides
