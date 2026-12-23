/-
Marked bundles over two cobordisms with the same limit may be joined.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.CodimTwo
import Canon.Lemmas.FurtherProofs.FoamMaps.JoinedConnection
import Canon.Lemmas.FurtherProofs.FoamMaps.PartMarking

/-!
# Marked bundles over a composite exist

Marked bundles over two cobordisms of bifolds whose limits at the ends which make up a neck are the
same may be joined to a marked bundle over the composite.

## Main result

* `FurtherProofs.FoamMaps.Composite.exists_isJoined`
-/

open scoped Manifold Topology
open Set Filter InstantonWeb GaugeAnalysis.WebProductCylinder
open InstantonWeb.CylinderModel (spaceProj)

noncomputable section

namespace FurtherProofs.FoamMaps.Composite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' S'' U'' w'' : Set M} {A : BifoldAtlas 3 I M S} {A' : BifoldAtlas 3 I M S'}
  {A'' : BifoldAtlas 3 I M S''} {g : BifoldMetric A} {π : Perturbation A U w}
  {g' : BifoldMetric A'} {π' : Perturbation A' U' w'} {g'' : BifoldMetric A''}
  {π'' : Perturbation A'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X : CylinderCobordism g π g' π' S₁ U₁ w₁} {Y : CylinderCobordism g' π' g'' π'' S₂ U₂ w₂}
  {Z : CylinderCobordism g π g'' π'' S₃ U₃ w₃} (h : Composite X Y Z)

/-- Sets in the composite over the neck. -/
theorem mem_neck {R₁ R₂ R₃ : Set (ℝ × M)} {R' : Set M}
    (hR : IsStacked h.early h.late (h.middle 0) R₁ R' R₂ R₃)
    (hR₁ : ∀ t, 1 < t → {p | (t, p) ∈ R₁} = R') (hR₂ : ∀ t < 0, {p | (t, p) ∈ R₂} = R') {s : ℝ}
    (hs : s ∈ Ioo (-1) 1) (y : M) : (h.middle s, y) ∈ R₃ ↔ y ∈ R' := by
  rcases lt_trichotomy s 0 with h1 | rfl | h1
  · obtain ⟨h2, h3⟩ := h.middle_eq_early ⟨hs.1, h1⟩
    rw [h3, ← hR₁ _ (one_lt_two.trans h2), ← hR.1]
    rfl
  · exact Set.ext_iff.1 hR.2.2 y
  · obtain ⟨h2, h3⟩ := h.middle_eq_late ⟨h1, hs.2⟩
    rw [h3, ← hR₂ _ (h2.trans neg_one_lt_zero), ← hR.2.1]
    rfl

/-- The singular set, the marked region and the dual of the composite over the neck. -/
theorem mem_marking_neck {s : ℝ} (hs : s ∈ Ioo (-1) 1) (y : M) :
    ((h.middle s, y) ∈ S₃ ↔ y ∈ S') ∧ ((h.middle s, y) ∈ U₃ ↔ y ∈ U') ∧
      ((h.middle s, y) ∈ w₃ ↔ y ∈ w') := by
  refine ⟨?_, h.mem_neck h.isStacked_marking (fun t ht => (X.marking_right t ht).1)
    (fun t ht => (Y.marking_left t ht).1) hs y, h.mem_neck h.isStacked_dual
      (fun t ht => (X.marking_right t ht).2) (fun t ht => (Y.marking_left t ht).2) hs y⟩
  have hn := h.isPiece_middle
  obtain ⟨i, x, hx, rfl⟩ := A'.exists_chart y
  have h1 := Z.atlas.chart_mem_iff _ _ (hn.timeCons_mem hs hx)
  rw [hn.chart_timeCons i hs hx, hn.axes_eq, isFree_map] at h1
  exact h1.trans (A'.chart_mem_iff i x hx).symm

variable {c₁ : MarkedConnection X.atlas U₁ w₁} {β : MarkedConnection A' U' w'}
  {c₂ : MarkedConnection Y.atlas U₂ w₂}

/-- The pieces of the lift are open and cover the marked region. -/
theorem exists_piece :
    (∀ p ∈ h.pieces c₁ β c₂, IsOpen p.2 ∧ ∀ x ∈ p.2, Z.atlas.IsRegularPoint p.1 x ∧
      Z.atlas.chart p.1 x ∈ U₃ \ (S₃ ∪ w₃)) ∧
    ∀ m ∈ U₃ \ (S₃ ∪ w₃), ∃ p ∈ h.pieces c₁ β c₂, ∃ x ∈ p.2, Z.atlas.chart p.1 x = m := by
  have he : Prod.map h.early id ⁻¹' (U₃ \ (S₃ ∪ w₃)) = U₁ \ (S₁ ∪ w₁) := by
    rw [preimage_sdiff, preimage_union, h.isStacked_marking.1, h.isStacked_dual.1,
      h.isPart_early.preimage_eq]
  have hl : Prod.map h.late id ⁻¹' (U₃ \ (S₃ ∪ w₃)) = U₂ \ (S₂ ∪ w₂) := by
    rw [preimage_sdiff, preimage_union, h.isStacked_marking.2.1, h.isStacked_dual.2.1,
      h.isPart_late.preimage_eq]
  have hn := h.isPiece_middle
  have h0 (y : M) {s : ℝ} (hs : s ∈ Ioo (-1) 1) :
      (h.middle s, y) ∈ U₃ \ (S₃ ∪ w₃) ↔ y ∈ U' \ (S' ∪ w') := by
    obtain ⟨h1, h2, h3⟩ := h.mem_marking_neck hs y
    exact and_congr h2 (not_congr (or_congr h1 h3))
  constructor
  · rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · obtain ⟨ho, hx⟩ := c₁.spin.isOpen_piece p hp
      exact ⟨ho, fun x hx' => ⟨h.isPart_early.isRegularPoint_iff.2 (hx x hx').1,
        h.isPart_early.chart_eq _ (hx x hx').1.1 ▸ he.superset (hx x hx').2⟩⟩
    · obtain ⟨ho, hx⟩ := c₂.spin.isOpen_piece p hp
      exact ⟨ho, fun x hx' => ⟨h.isPart_late.isRegularPoint_iff.2 (hx x hx').1,
        h.isPart_late.chart_eq _ (hx x hx').1.1 ▸ hl.superset (hx x hx').2⟩⟩
    · obtain ⟨ho, hx⟩ := β.spin.isOpen_piece p hp
      refine ⟨(isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
        (ho.preimage spaceProj.continuous), fun x hx' => ⟨⟨(hn.domain_eq _).superset
          ⟨hx'.1, (hx _ hx'.2).1.1⟩, hn.axes_eq _ ▸ isFree_map.2 (hx _ hx'.2).1.2⟩, ?_⟩⟩
      exact chart_of_isPiece hn hx'.1 (hx _ hx'.2).1.1 ▸ (h0 _ hx'.1).2 (hx _ hx'.2).2
  · rintro ⟨τ, y⟩ hy
    rcases lt_trichotomy τ (h.middle 0) with h3 | rfl | h3
    · obtain ⟨t, rfl⟩ := h.range_early.superset h3
      obtain ⟨p, hp, x, hx, e⟩ := c₁.spin.exists_piece (t, y) (he.subset hy)
      exact ⟨_, .inl ⟨p, hp, rfl⟩, x, hx, (h.isPart_early.chart_eq _
        ((c₁.spin.isOpen_piece p hp).2 x hx).1.1).trans (e ▸ rfl)⟩
    · obtain ⟨p, hp, x, hx, e⟩ := β.spin.exists_piece y ((h0 y (by simp)).1 hy)
      exact ⟨_, .inr (.inr ⟨p, hp, rfl⟩), timeCons 0 x, ⟨by simp [timeCons], hx⟩,
        (hn.chart_timeCons _ (by simp) ((β.spin.isOpen_piece p hp).2 x hx).1.1).trans (e ▸ rfl)⟩
    · obtain ⟨t, rfl⟩ := h.range_late.superset h3
      obtain ⟨p, hp, x, hx, e⟩ := c₂.spin.exists_piece (t, y) (hl.subset hy)
      exact ⟨_, .inr (.inl ⟨p, hp, rfl⟩), x, hx, (h.isPart_late.chart_eq _
        ((c₂.spin.isOpen_piece p hp).2 x hx).1.1).trans (e ▸ rfl)⟩

variable (c₁ β c₂) in
include h c₁ β c₂ in
/-- The dual is a submanifold of codimension two. -/
theorem isCodimTwoAt {m : ℝ × M} (hm : m ∈ (w₃ ∩ U₃) \ S₃) : IsCodimTwoAt 4 (U₃ \ S₃) w₃ m := by
  obtain ⟨τ, y⟩ := m
  rcases lt_trichotomy τ (h.middle 0) with h1 | rfl | h1
  · obtain ⟨t, rfl⟩ := h.range_early.superset h1
    exact h.isPart_early.isCodimTwoAt c₁ h.isStacked_marking.1 h.isStacked_dual.1 (m := (t, y)) hm
  · have h0 : (0 : ℝ) ∈ Ioo (-1) 1 := by simp
    obtain ⟨h1, h2, h3⟩ := h.mem_marking_neck h0 y
    have hy : y ∈ (w' ∩ U') \ S' := ⟨⟨h3.1 hm.1.1, h2.1 hm.1.2⟩, fun h' => hm.2 (h1.2 h')⟩
    have h4 := (β.isMarking.2 y hy).1
    have h5 : 𝓝 (h.middle 0, y) = _ := h.isPiece_middle.nhds_eq h0 y
    refine isCodimTwoAt_congr (GaugeAnalysis.Marking.isCodimTwoAt_prod h4 hy.1.1 (h.middle 0)
      Subset.rfl) ?_ ?_ <;> rw [h5] <;> refine eventually_map.2 ?_
    · filter_upwards [prod_mem_nhds (isOpen_Ioo.mem_nhds h0) univ_mem] with p hp
      exact (and_iff_right trivial).trans (h.mem_marking_neck hp.1 p.2).2.2.symm
    · filter_upwards [prod_mem_nhds (isOpen_Ioo.mem_nhds h0) h4.1] with p hp
      obtain ⟨h6, h7, -⟩ := h.mem_marking_neck hp.1 p.2
      exact ⟨h7.2 hp.2.1, fun h' => hp.2.2 (h6.1 h')⟩
  · obtain ⟨t, rfl⟩ := h.range_late.superset h1
    exact h.isPart_late.isCodimTwoAt c₂ h.isStacked_marking.2.1 h.isStacked_dual.2.1 (m := (t, y))
      hm

/-- The lift is a marking. -/
theorem isMarking {P : BifoldBundle Z.atlas} (hP : P.transition = h.frames c₁ β c₂)
    {L : SpinLift P (U₃ \ (S₃ ∪ w₃))} (hL : L.pieces = h.pieces c₁ β c₂)
    (hL' : L.lift = h.quaternions c₁ β c₂) : L.IsMarking U₃ w₃ := by
  refine ⟨rfl, fun m hm => ⟨h.isCodimTwoAt c₁ β c₂ hm, fun N hN hmN hNU L' hc => ?_⟩⟩
  -- a point of the dual which is not in the middle of the neck
  obtain ⟨⟨τ, y⟩, hm, hmN, h3⟩ : ∃ m ∈ (w₃ ∩ U₃) \ S₃, m ∈ N ∧ m.1 ≠ h.middle 0 := by
    by_cases h3 : m.1 = h.middle 0
    · obtain ⟨τ, y⟩ := m
      obtain rfl : τ = h.middle 0 := h3
      have h4 : Tendsto (Prod.map h.middle id) (𝓝 (0, y)) (𝓝 (h.middle 0, y)) :=
        (h.isPiece_middle.nhds_eq (by simp) y).ge
      obtain ⟨s, h5, hs⟩ := (((h4.comp ((Continuous.prodMk_left y).tendsto 0)).eventually
        (hN.mem_nhds hmN)).filter_mono nhdsWithin_le_nhds |>.and
          (Ioo_mem_nhdsLT (neg_one_lt_zero : (-1 : ℝ) < 0))).exists
      obtain ⟨h6, h7, h8⟩ := h.mem_marking_neck (s := 0) (by simp) y
      obtain ⟨h9, h10, h11⟩ := h.mem_marking_neck ⟨hs.1, hs.2.trans one_pos⟩ y
      exact ⟨(h.middle s, y), ⟨⟨h11.2 (h8.1 hm.1.1), h10.2 (h7.1 hm.1.2)⟩,
        fun h' => hm.2 (h6.2 (h9.1 h'))⟩, h5, (h.middle_lt hs).ne⟩
    · exact ⟨m, hm, hmN, h3⟩
  rcases h3.lt_or_gt with h3 | h3
  · obtain ⟨t, rfl⟩ := h.range_early.superset h3
    exact h.isPart_early.not_isCompatible (c := c₁) (m := (t, y))
      (fun i l => hP ▸ h.frames_index _ _) (fun p hp => hL ▸ .inl ⟨p, hp, rfl⟩)
        (fun p q => hL' ▸ h.quaternions_index _ _ _ _) h.isStacked_marking.1 h.isStacked_dual.1 hm
          hN hmN hNU L' hc
  · obtain ⟨t, rfl⟩ := h.range_late.superset h3
    exact h.isPart_late.not_isCompatible (c := c₂) (m := (t, y))
      (fun i l => hP ▸ h.frames_index _ _) (fun p hp => hL ▸ .inr (.inl ⟨p, hp, rfl⟩))
        (fun p q => hL' ▸ h.quaternions_index _ _ _ _) h.isStacked_marking.2.1
          h.isStacked_dual.2.1 hm hN hmN hNU L' hc

/-- **Marked bundles may be joined.** -/
theorem exists_isJoined (h₁ : IsMarkedPullBack c₁ β (Ioi 1) X.right.index)
    (h₂ : IsMarkedPullBack c₂ β (Iio 0) Y.left.index) : ∃ c, h.IsJoined c₁ β c₂ c := by
  have hm := h.hasLocalModels h₁ h₂
  have hn := h.isPiece_middle
  obtain ⟨P, hP⟩ := hm.exists_bundle fun j => by
    obtain ⟨i | i | i, rfl⟩ := h.index.surjective j
    · exact ⟨_, _, c₁.bundle, i, (h.isPart_early.axes_eq i).symm,
        (h.isPart_early.domain_eq i).subset, fun x y _ _ _ => congrFun₂ (h.frames_index _ _) x y⟩
    · exact ⟨_, _, c₂.bundle, i, (h.isPart_late.axes_eq i).symm,
        (h.isPart_late.domain_eq i).subset, fun x y _ _ _ => congrFun₂ (h.frames_index _ _) x y⟩
    · exact ⟨_, _, bundle β.bundle, (none, i), (hn.axes_eq i).symm,
        (isLocalCharts_neck hn).target_subset i,
          fun x y _ _ _ => congrFun₂ (h.frames_index _ _) x y⟩
  obtain ⟨B, hB⟩ := h.exists_isConnection hP
  obtain ⟨L, hL, hL'⟩ := hm.exists_spinLift hP h.exists_piece.1 h.exists_piece.2
  refine ⟨⟨P, B, hB, L, h.isMarking hP hL hL'⟩,
    ⟨fun i j {x y} _ _ _ => congrFun₂ (hP ▸ h.frames_index _ _) x y,
      fun {p} hp => hL ▸ .inl ⟨p, hp, rfl⟩,
        fun {p q} _ _ x _ y _ _ => congrFun₂ (hL' ▸ h.quaternions_index _ _ _ _) x y⟩,
    ⟨fun i j {x y} _ _ _ => congrFun₂ (hP ▸ h.frames_index _ _) x y,
      fun {p} hp => hL ▸ .inr (.inl ⟨p, hp, rfl⟩),
        fun {p q} _ _ x _ y _ _ => congrFun₂ (hL' ▸ h.quaternions_index _ _ _ _) x y⟩,
    ⟨fun i j x y _ _ _ t _ => congrFun₂ (hP ▸ h.frames_index _ _) (timeCons t x) (timeCons t y),
      fun p hp => hL ▸ .inr (.inr ⟨p, hp, rfl⟩), fun p _ q _ x _ y _ _ t _ => ?_⟩,
    fun i {s x} hs hx => ?_, fun i {s x} hs hx => ?_⟩
  · rw [hL', h.quaternions_index]
    simp only [Sum.map_inr, slice_neck]
    rfl
  · have h3 := X.right.isPiece isOpen_Ioi
    rw [hP, h.frames_index]
    exact c₁.bundle.transition_self _ (timeCons (1 - s⁻¹) x) ⟨h3.timeCons_mem
      (one_lt_two.trans (h.middle_eq_early hs).1) hx.1, h3.axes_eq i ▸ isFree_map.2 hx.2⟩
  · have h3 := Y.left.isPiece isOpen_Iio
    rw [hP, h.frames_index, ← zero_sub]
    exact c₂.bundle.transition_self _ (timeCons (0 - s⁻¹) x) ⟨h3.timeCons_mem
      ((zero_sub s⁻¹).symm ▸ (h.middle_eq_late hs).1.trans neg_one_lt_zero) hx.1,
        h3.axes_eq i ▸ isFree_map.2 hx.2⟩

end FurtherProofs.FoamMaps.Composite
