/-
The two resolutions of a generic closed curve at a double point.
-/
import Canon.Lemmas.MarkedSurface.SphereCharts
import Canon.Lemmas.FurtherNotions.LoopClass.ReversedLoop

/-!
# The resolutions at a double point

The image of a generic closed curve has a crossing at each double point.  One of its resolutions
is the union of the two parts of the curve at the double point, the other one is the curve with one
part reversed, with all corners rounded off.

* `FurtherNotions.LoopClass.IsPart.mem_range_iff`, `FurtherNotions.LoopClass.mem_range_reversed_iff`: the
  points of these curves.
* `FurtherNotions.LoopClass.IsCornerChart.isResolution`
-/

open Set Topology MarkedSurface

namespace FurtherNotions.LoopClass

variable {S : Type*} [TopologicalSpace S] {c : ℝ → S} {T s t η : ℝ} {e : OpenPartialHomeomorph S ℂ}

/-- The points of one part of the closed curve, with its corner rounded off. -/
theorem IsPart.mem_range_iff {a b ε₁ ε₂ : ℝ} (hp : IsPart c T s e a b ε₁ ε₂)
    (he : {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ e.target) {x : S} :
    x ∈ range (fun u => bend e ε₁ ε₂ (c (toIcoMod hp.pos a u))) ↔
      (x ∈ closedSquare e ∧ e x ∈ side ε₁ ε₂) ∨ (x ∉ closedSquare e ∧ x ∈ c '' Ico a b) := by
  have hmod : ∀ u, toIcoMod hp.pos a u ∈ Ico a b := fun u =>
    ⟨(toIcoMod_mem_Ico hp.pos a u).1, by linarith [(toIcoMod_mem_Ico hp.pos a u).2]⟩
  have hself : ∀ u ∈ Ico a b, toIcoMod hp.pos a u = u := fun u hu =>
    (toIcoMod_eq_self hp.pos).2 ⟨hu.1, by linarith [hu.2]⟩
  constructor
  · rintro ⟨u, rfl⟩
    by_cases hu : c (toIcoMod hp.pos a u) ∈ closedSquare e
    · obtain ⟨h1, h2⟩ := apply_bend he hp.abs_left hp.abs_right hu
      refine Or.inl ⟨h1, ?_⟩
      dsimp only
      rw [h2]
      exact bendPlane_mem_side hp.abs_left hp.abs_right (hp.mem_corner _ (hmod u) hu.1) hu.2
    · dsimp only
      rw [bend_of_notMem hu]
      exact Or.inr ⟨hu, _, hmod u, rfl⟩
  · rintro (⟨hx, hxs⟩ | ⟨hx, u, hu, rfl⟩)
    · obtain ⟨z, hz, hz1, hzx⟩ := exists_mem_corner_of_mem_side hp.abs_left hp.abs_right hxs
      have hzt : z ∈ e.target := he hz1
      obtain ⟨u, hu, huz⟩ := hp.exists_of_mem _ (e.map_target hzt) (by rwa [e.right_inv hzt])
      have hus : c u ∈ closedSquare e := by
        rw [huz]
        exact ⟨e.map_target hzt, by rwa [e.right_inv hzt]⟩
      obtain ⟨h1, h2⟩ := apply_bend he hp.abs_left hp.abs_right hus
      refine ⟨u, e.injOn ?_ hx.1 ?_⟩
      · dsimp only
        rw [hself u hu]
        exact h1.1
      · dsimp only
        rw [hself u hu, h2, huz, e.right_inv hzt, hzx]
    · exact ⟨u, by dsimp only; rw [hself u hu, bend_of_notMem hx]⟩

/-- The reversed curve runs through the whole corner on the left above. -/
theorem exists_reversal_eq_of_mem_left (h : IsGenericLoop c T) (he : IsCornerChart c T s t e η)
    {x : S} (hx : x ∈ e.source) (hxc : e x ∈ corner (-1) 1) :
    ∃ u ∈ Ico ((s + t - T) / 2) ((s + t - T) / 2 + T),
      reversal c s t u = x ∧ reversalSign s t u = -1 := by
  have hη := he.pos
  have hl := he.lt_left
  have hr := he.lt_right
  obtain ⟨v, rfl⟩ := (he.mem_range_iff x hx).2 (hxc.elim (fun h1 => Or.inr h1.1)
    fun h1 => Or.inl h1.1)
  rcases he.cases h hx with ⟨b, hb, hc, hre, him⟩ | ⟨b, hb, hc, hre, him⟩ |
    ⟨b, hb, hc, hre, him⟩ | ⟨b, hb, hc, hre, him⟩ | ⟨hc, -, -⟩
  · rcases hxc with h1 | h1
    · linarith [h1.2]
    · linarith [h1.1]
  · refine ⟨s - b, ⟨by linarith [hb.2], by linarith [hb.1]⟩, ?_, if_pos (by linarith [hb.1])⟩
    rw [reversal, if_neg fun h1 => by linarith [h1.1, hb.1], h.apply_eq hc]
  · refine ⟨s + b, ⟨by linarith [hb.1], by linarith [hb.2]⟩, ?_, if_pos (by linarith [hb.2])⟩
    rw [reversal, if_pos ⟨by linarith [hb.1], by linarith [hb.2]⟩, h.apply_eq hc]
    congr 1
    ring
  · rcases hxc with h1 | h1
    · linarith [h1.1]
    · linarith [h1.2]
  · refine ⟨s, ⟨by linarith, by linarith⟩, ?_, if_pos (by linarith)⟩
    rw [reversal, if_pos ⟨le_rfl, by linarith⟩, add_sub_cancel_left, hc, he.double]

/-- The reversed curve runs through the whole corner on the right below. -/
theorem exists_reversal_eq_of_mem_right (h : IsGenericLoop c T) (he : IsCornerChart c T s t e η)
    {x : S} (hx : x ∈ e.source) (hxc : e x ∈ corner 1 (-1)) :
    ∃ u ∈ Ico ((s + t - T) / 2) ((s + t - T) / 2 + T),
      reversal c s t u = x ∧ reversalSign s t u = 1 := by
  have hη := he.pos
  have hl := he.lt_left
  have hr := he.lt_right
  obtain ⟨v, rfl⟩ := (he.mem_range_iff x hx).2 (hxc.elim (fun h1 => Or.inr h1.1)
    fun h1 => Or.inl h1.1)
  rcases he.cases h hx with ⟨b, hb, hc, hre, him⟩ | ⟨b, hb, hc, hre, him⟩ |
    ⟨b, hb, hc, hre, him⟩ | ⟨b, hb, hc, hre, him⟩ | ⟨hc, -, -⟩
  · refine ⟨t - b, ⟨by linarith [hb.2], by linarith [hb.1]⟩, ?_, if_neg (by linarith [hb.2])⟩
    rw [reversal, if_pos ⟨by linarith [hb.2], by linarith [hb.1]⟩, h.apply_eq hc]
    congr 1
    ring
  · rcases hxc with h1 | h1
    · linarith [h1.2]
    · linarith [h1.1]
  · rcases hxc with h1 | h1
    · linarith [h1.1]
    · linarith [h1.2]
  · refine ⟨t + b, ⟨by linarith [hb.1], by linarith [hb.2]⟩, ?_, if_neg (by linarith [hb.1])⟩
    rw [reversal, if_neg fun h1 => by linarith [h1.2, hb.1], h.apply_eq hc]
  · refine ⟨t, ⟨by linarith, by linarith⟩, ?_, if_neg (by linarith)⟩
    rw [reversal, if_pos ⟨by linarith, le_rfl⟩, add_sub_cancel_right, hc]

/-- The points of the closed curve with one part reversed, with its corners rounded off. -/
theorem mem_range_reversed_iff (h : IsGenericLoop c T) (he : IsCornerChart c T s t e η) {x : S} :
    x ∈ range (fun u => bend e (reversalSign s t (toIcoMod h.pos ((s + t - T) / 2) u))
      (-reversalSign s t (toIcoMod h.pos ((s + t - T) / 2) u))
      (reversal c s t (toIcoMod h.pos ((s + t - T) / 2) u))) ↔
      (x ∈ closedSquare e ∧ (e x ∈ side (-1) 1 ∨ e x ∈ side 1 (-1))) ∨
        (x ∉ closedSquare e ∧ x ∈ range c) := by
  have hη := he.pos
  have hl := he.lt_left
  have hr := he.lt_right
  have h1' : |(-1 : ℝ)| = 1 := by simp
  have hself : ∀ u ∈ Ico ((s + t - T) / 2) ((s + t - T) / 2 + T),
      toIcoMod h.pos ((s + t - T) / 2) u = u := fun u hu => (toIcoMod_eq_self h.pos).2 hu
  constructor
  · rintro ⟨u, rfl⟩
    dsimp only
    have hv := toIcoMod_mem_Ico h.pos ((s + t - T) / 2) u
    set v := toIcoMod h.pos ((s + t - T) / 2) u
    by_cases hu : reversal c s t v ∈ closedSquare e
    · have hD := abs_reversalSign s t v
      obtain ⟨h1, h2⟩ := apply_bend he.square hD ((abs_neg _).trans hD) hu
      refine Or.inl ⟨h1, ?_⟩
      rw [h2]
      rcases reversal_mem_corner h he hv hu.1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · have h5 : reversalSign s t v = -1 := if_pos (by linarith [(abs_lt.1 h3).2])
        rw [h5, neg_neg]
        exact Or.inl (bendPlane_mem_side h1' abs_one h4 hu.2)
      · have h5 : reversalSign s t v = 1 := if_neg (by linarith [(abs_lt.1 h3).1])
        rw [h5]
        exact Or.inr (bendPlane_mem_side abs_one h1' h4 hu.2)
    · rw [bend_of_notMem hu]
      refine Or.inr ⟨hu, ?_⟩
      unfold reversal
      split_ifs
      exacts [mem_range_self _, mem_range_self _]
  · rintro (⟨hx, hxs | hxs⟩ | ⟨hx, v, rfl⟩)
    · obtain ⟨z, hz, hz1, hzx⟩ := exists_mem_corner_of_mem_side h1' abs_one hxs
      have hzt : z ∈ e.target := he.square hz1
      obtain ⟨u, hu, huz, hD⟩ := exists_reversal_eq_of_mem_left h he (e.map_target hzt)
        (by rwa [e.right_inv hzt])
      have hus : reversal c s t u ∈ closedSquare e := by
        rw [huz]
        exact ⟨e.map_target hzt, by rwa [e.right_inv hzt]⟩
      obtain ⟨h1, h2⟩ := apply_bend he.square h1' abs_one hus
      refine ⟨u, ?_⟩
      dsimp only
      rw [hself u hu, hD, neg_neg]
      exact e.injOn h1.1 hx.1 (by rw [h2, huz, e.right_inv hzt, hzx])
    · obtain ⟨z, hz, hz1, hzx⟩ := exists_mem_corner_of_mem_side abs_one h1' hxs
      have hzt : z ∈ e.target := he.square hz1
      obtain ⟨u, hu, huz, hD⟩ := exists_reversal_eq_of_mem_right h he (e.map_target hzt)
        (by rwa [e.right_inv hzt])
      have hus : reversal c s t u ∈ closedSquare e := by
        rw [huz]
        exact ⟨e.map_target hzt, by rwa [e.right_inv hzt]⟩
      obtain ⟨h1, h2⟩ := apply_bend he.square abs_one h1' hus
      refine ⟨u, ?_⟩
      dsimp only
      rw [hself u hu, hD]
      exact e.injOn h1.1 hx.1 (by rw [h2, huz, e.right_inv hzt, hzx])
    · obtain ⟨w, hw, hwv⟩ := Congruent.exists_mem_Ico h.pos ((s + t - T) / 2) v
      rw [← h.apply_eq hwv] at hx ⊢
      by_cases hst : w ∈ Icc s t
      · refine ⟨s + t - w, ?_⟩
        have h1 : s + t - w ∈ Icc s t := ⟨by linarith [hst.2], by linarith [hst.1]⟩
        have h2 : reversal c s t (s + t - w) = c w := by
          rw [reversal, if_pos h1, sub_sub_cancel]
        dsimp only
        rw [hself _ ⟨by linarith [h1.1], by linarith [h1.2]⟩, h2, bend_of_notMem hx]
      · refine ⟨w, ?_⟩
        dsimp only
        rw [hself _ hw, reversal, if_neg hst, bend_of_notMem hx]

/-- The two smoothings of the cross, in terms of the sides of the square. -/
theorem mem_smoothing_iff (ε : ℝ) (z : ℂ) : z ∈ smoothing ε ↔
    (norm₁ z ≤ 1 ∧ (z ∈ side 1 ε ∨ z ∈ side (-1) (-ε))) ∨ (¬ norm₁ z ≤ 1 ∧ z ∈ cross) := by
  have h1 : norm₁ z = |z.re| + |z.im| := rfl
  have h2 : (0 ≤ 1 * z.re ∧ 0 ≤ ε * z.im) ∨ (0 ≤ -1 * z.re ∧ 0 ≤ -ε * z.im) ↔
      0 ≤ ε * (z.re * z.im) := by
    have h3 : ∀ a b : ℝ, (0 ≤ 1 * a ∧ 0 ≤ b) ∨ (0 ≤ -1 * a ∧ 0 ≤ -b) ↔ 0 ≤ a * b := fun a b => by
      rw [one_mul, neg_one_mul, neg_nonneg, neg_nonneg, mul_nonneg_iff]
    rw [neg_mul ε, h3, mul_left_comm]
  have h3 : z ∈ cross → 0 ≤ ε * (z.re * z.im) := by
    rintro (h | h) <;> simp [h]
  simp only [smoothing, side, mem_ofPred_eq, ← h1, ← and_or_left, h2]
  rcases lt_trichotomy (norm₁ z) 1 with h4 | h4 | h4
  · simp [h4.not_ge, h4.ne, h4.le]
  · simp only [h4, le_refl, true_and, not_true, false_and, or_false, or_iff_right_iff_imp]
    exact h3
  · simp [h4.not_ge, h4.ne', h4.le]

/-- **The resolutions of a generic closed curve at a double point** are the union of its two parts
and the curve with one part reversed, with all corners rounded off. -/
theorem IsCornerChart.isResolution {M : Set S} (h : IsGenericLoop c T)
    (he : IsCornerChart c T s t e η) (hM : Disjoint e.source M) :
    IsResolution M (range c) (c s)
      (range (fun u => bend e 1 1 (c (toIcoMod (he.isPart h).pos s u))) ∪
        range fun u => bend e (-1) (-1) (c (toIcoMod (he.isPart' h).pos t u)))
      (range fun u => bend e (reversalSign s t (toIcoMod h.pos ((s + t - T) / 2) u))
        (-reversalSign s t (toIcoMod h.pos ((s + t - T) / 2) u))
        (reversal c s t (toIcoMod h.pos ((s + t - T) / 2) u))) := by
  have hout : ∀ x ∉ e.source, x ∉ closedSquare e := fun x hx h1 => hx h1.1
  -- the two parts cover the curve
  have hcover : ∀ x, x ∈ c '' Ico s t ∨ x ∈ c '' Ico t (s + T) ↔ x ∈ range c := by
    intro x
    constructor
    · rintro (⟨u, -, rfl⟩ | ⟨u, -, rfl⟩) <;> exact mem_range_self u
    · rintro ⟨u, rfl⟩
      obtain ⟨v, hv, hvu⟩ := Congruent.exists_mem_Ico h.pos s u
      rw [← h.apply_eq hvu]
      rcases lt_or_ge v t with h1 | h1
      · exact Or.inl ⟨v, ⟨hv.1, h1⟩, rfl⟩
      · exact Or.inr ⟨v, ⟨h1, hv.2⟩, rfl⟩
  have hK₁ : ∀ x, x ∈ range (fun u => bend e 1 1 (c (toIcoMod (he.isPart h).pos s u))) ∪
        range (fun u => bend e (-1) (-1) (c (toIcoMod (he.isPart' h).pos t u))) ↔
      (x ∈ closedSquare e ∧ (e x ∈ side 1 1 ∨ e x ∈ side (-1) (-1))) ∨
        (x ∉ closedSquare e ∧ x ∈ range c) := by
    intro x
    rw [mem_union, (he.isPart h).mem_range_iff he.square, (he.isPart' h).mem_range_iff he.square,
      ← hcover]
    tauto
  refine ⟨e, he.mem, he.apply_eq, he.square, fun x hx => (disjoint_left.1 hM hx.1 hx.2).elim,
    (image_inter_source_eq_iff e).2 he.mem_range_iff,
    (image_inter_source_eq_iff e).2 fun x hx => ?_,
    (image_inter_source_eq_iff e).2 fun x hx => ?_, ?_, ?_⟩
  · rw [hK₁, mem_smoothing_iff, he.mem_range_iff x hx, closedSquare]
    simp only [mem_ofPred_eq, hx, true_and]
  · rw [mem_range_reversed_iff h he, mem_smoothing_iff, he.mem_range_iff x hx,
      closedSquare, or_comm (a := e x ∈ side (-1) 1)]
    simp only [mem_ofPred_eq, hx, true_and, neg_neg]
  · ext x
    refine and_congr_left fun hx => ?_
    rw [hK₁]
    have := hout x hx
    tauto
  · ext x
    refine and_congr_left fun hx => ?_
    rw [mem_range_reversed_iff h he]
    have := hout x hx
    tauto

end FurtherNotions.LoopClass
