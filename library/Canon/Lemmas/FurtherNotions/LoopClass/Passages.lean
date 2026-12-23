/-
The two passages of a generic closed curve through a double point.
-/
import Canon.Lemmas.FurtherNotions.LoopClass.CornerChart

/-!
# The two passages through a double point

Near a double point the two short pieces of a generic closed curve that pass through the point
are the two axes of a chart, and the curve has no other points there.

* `FurtherNotions.LoopClass.IsGenericLoop.exists_passageChart`
-/

open Set Topology MarkedSurface

namespace FurtherNotions.LoopClass

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- **The two passages through a double point** are the axes of a chart, in which the curve has no
other points and no other double point. -/
theorem IsGenericLoop.exists_passageChart {c : ℝ → S} {T u v δ : ℝ} (h : IsGenericLoop c T)
    (hc : c u = c v) (hδ : 0 < δ) (h₁ : u + δ ≤ v - δ) (h₂ : v + δ ≤ u + T - δ) {W : Set S}
    (hW : W ∈ 𝓝 (c u)) :
    ∃ e : OpenPartialHomeomorph S ℂ, c u ∈ e.source ∧ e (c u) = 0 ∧ e.source ⊆ W ∧
      (∀ y ∈ e.source, (y ∈ c '' Ioo (u - δ) (u + δ) ↔ (e y).im = 0)) ∧
      (∀ y ∈ e.source, (y ∈ c '' Ioo (v - δ) (v + δ) ↔ (e y).re = 0)) ∧
      (∀ y ∈ e.source, (y ∈ range c ↔ e y ∈ cross)) ∧
      ∀ a b, c a ∈ e.source → c a ≠ c u → c a = c b → Congruent T a b := by
  obtain ⟨e, η, he, heW⟩ := h.exists_isCornerChart (by linarith) (by linarith) hc
    isOpen_interior (mem_interior_iff_mem_nhds.2 hW)
  have hn : ¬ Congruent T v u := fun h1 => h1.false_of_lt (by linarith) (by linarith)
  have hpre := (h.double v u hc.symm hn).1
  obtain ⟨U, hU, hUo, huU⟩ := eventually_nhds_iff.1
    (eventually_exists_near_of_periodic_of_t2 h.continuous h.pos h.periodic {v, u} (p := c v)
      (fun w hw => (hpre w hw).elim (fun ⟨n, hn⟩ => ⟨v, by simp, n, by rw [hn]; ring⟩)
        fun ⟨n, hn⟩ => ⟨u, by simp, n, by rw [hn]; ring⟩) (lt_min hδ he.pos))
  -- the points of the curve in the chart
  have key : ∀ y ∈ e.source, y ∈ U → y ∈ range c →
      (∃ w, |w| < δ ∧ c (u + w) = y ∧ (e y).im = 0) ∨
        ∃ w, |w| < δ ∧ c (v + w) = y ∧ (e y).re = 0 := by
    intro y hy hyU hyc
    obtain ⟨τ, hτ, w, hw, rfl⟩ := hU y hyU hyc
    rw [lt_min_iff] at hw
    have hw' := abs_lt.1 hw.2
    rcases Finset.mem_insert.1 hτ with rfl | hτ
    · refine Or.inr ⟨w, hw.1, rfl, ?_⟩
      rcases lt_trichotomy w 0 with hw0 | rfl | hw0
      · have h3 := he.up (-w) ⟨by linarith, by linarith⟩ (by rwa [sub_neg_eq_add])
        rw [sub_neg_eq_add] at h3
        exact h3.1
      · rw [add_zero, ← hc, he.apply_eq, Complex.zero_re]
      · exact (he.down w ⟨hw0, hw'.2⟩ hy).1
    · obtain rfl := Finset.mem_singleton.1 hτ
      refine Or.inl ⟨w, hw.1, rfl, ?_⟩
      rcases lt_trichotomy w 0 with hw0 | rfl | hw0
      · have h3 := he.left (-w) ⟨by linarith, by linarith⟩ (by rwa [sub_neg_eq_add])
        rw [sub_neg_eq_add] at h3
        exact h3.2
      · rw [add_zero, he.apply_eq, Complex.zero_im]
      · exact (he.right w ⟨hw0, hw'.2⟩ hy).2
  have hcentre : ∀ y ∈ e.source, (e y).re = 0 → (e y).im = 0 → y = c u := fun y hy h3 h4 =>
    e.injOn hy he.mem ((Complex.ext h3 h4).trans he.apply_eq.symm)
  refine ⟨e.restrOpen U hUo, ⟨he.mem, hc ▸ huU⟩, he.apply_eq,
    fun y hy => interior_subset (heW hy.1), fun y hy => ?_, fun y hy => ?_,
    fun y hy => he.mem_range_iff y hy.1, fun a b ha => he.inj a b ha.1⟩
  · change _ ↔ (e y).im = 0
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases key _ hy.1 hy.2 ⟨a, rfl⟩ with ⟨w, -, -, hw⟩ | ⟨w, hw, hwa, hre⟩
      · exact hw
      · by_cases h3 : c a = c u
        · rw [h3, he.apply_eq, Complex.zero_im]
        · have h4 := abs_lt.1 hw
          exact ((he.inj a _ hy.1 h3 hwa.symm).symm.false_of_lt (by linarith [ha.2])
            (by linarith [ha.1])).elim
    · intro him
      rcases key y hy.1 hy.2 ((he.mem_range_iff y hy.1).2 (Or.inr him)) with
        ⟨w, hw, rfl, -⟩ | ⟨w, -, -, hre⟩
      · have h4 := abs_lt.1 hw
        exact ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
      · exact ⟨u, ⟨by linarith, by linarith⟩, (hcentre y hy.1 hre him).symm⟩
  · change _ ↔ (e y).re = 0
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases key _ hy.1 hy.2 ⟨a, rfl⟩ with ⟨w, hw, hwa, him⟩ | ⟨w, -, -, hw⟩
      · by_cases h3 : c a = c u
        · rw [h3, he.apply_eq, Complex.zero_re]
        · have h4 := abs_lt.1 hw
          exact ((he.inj a _ hy.1 h3 hwa.symm).false_of_lt (by linarith [ha.1])
            (by linarith [ha.2])).elim
      · exact hw
    · intro hre
      rcases key y hy.1 hy.2 ((he.mem_range_iff y hy.1).2 (Or.inl hre)) with
        ⟨w, -, -, him⟩ | ⟨w, hw, rfl, -⟩
      · exact ⟨v, ⟨by linarith, by linarith⟩, hc.symm.trans (hcentre y hy.1 hre him).symm⟩
      · have h4 := abs_lt.1 hw
        exact ⟨_, ⟨by linarith, by linarith⟩, rfl⟩

end FurtherNotions.LoopClass
