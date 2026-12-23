/-
Rooms at a corner and a finger there.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.Corner
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.RoomFingers

/-!
# Rooms at a corner

A room stays connected if a square at one of its corners is taken away.  So a small finger across an
alpha line at a corner leaves the rest of the room on the other side in one piece.

## Main definitions

* `FurtherProofs.BorderedSlides.cornerSquare`: the square at the corner of a quadrant.
* `FurtherProofs.BorderedSlides.closedTip`: the tip of a finger with its boundary.

## Main results

* `FurtherProofs.BorderedSlides.isPreconnected_room_diff`: a room without a square.
* `FurtherProofs.BorderedSlides.diff_subset_room_of_fingered`: a room after a finger.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem
open Canon.Floer.Heegaard.Examples (E2)

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Canon.ManifoldOrientation (𝓡 2) S} {m k : ℕ}
  {H H' : CurveSystem S m k} {E : Set S} {z : S}

/-- The closed square at the corner of a quadrant. -/
def cornerSquare (q : Fin 4) : Set E2 :=
  {v | ∀ i, v i * quadrant q i ∈ Icc (0 : ℝ) 1}

/-- The square at a corner is compact. -/
theorem isCompact_cornerSquare (q : Fin 4) : IsCompact (cornerSquare q) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_
    ((Metric.isBounded_closedBall (x := (0 : E2)) (r := 2)).subset fun v hv => ?_)
  · simp only [cornerSquare, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_Icc.preimage
      ((PiLp.continuous_apply 2 _ i).mul continuous_const)
  · have h : ∀ i, v i ^ 2 ≤ 1 := fun i => by
      obtain ⟨h0, h1⟩ := hv i
      have : quadrant q i ^ 2 = 1 := by fin_cases q <;> fin_cases i <;> simp [quadrant]
      nlinarith [mul_pow (v i) (quadrant q i) 2]
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_le_left (by norm_num), Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    linarith [h 0, h 1]

/-- The open square at a crossing in a chart. -/
def cornerBox {p : S} (c : H.CrossingChart o p) : Set S :=
  c.chart.symm '' {v | |v 0| < 1 ∧ |v 1| < 1}

/-- The open square at a crossing is open. -/
theorem isOpen_cornerBox {p : S} (c : H.CrossingChart o p) : IsOpen (cornerBox c) :=
  c.chart.isOpen_image_symm_of_subset_target
    ((isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 1)) continuous_const))
    fun v _ => c.mem_target v

/-- The rooms of the open square at a crossing are its quadrants. -/
theorem mem_room_cornerBox {p : S} (c : H.CrossingChart o p) {q : Fin 4} {y : S} :
    y ∈ room H (cornerBox c)ᶜ (c.chart.symm ((1 / 2 : ℝ) • quadrant q)) ↔
      ∃ v ∈ openQuadrant q, (|v 0| < 1 ∧ |v 1| < 1) ∧ c.chart.symm v = y := by
  have hinv : ∀ v : E2, c.chart (c.chart.symm v) = v := fun v => c.chart.right_inv (c.mem_target v)
  have hne : ∀ v ∈ openQuadrant q, v 0 ≠ 0 ∧ v 1 ≠ 0 := fun v hv =>
    ⟨fun h => by simp [openQuadrant, h] at hv, fun h => by simp [openQuadrant, h] at hv⟩
  have hm : (1 / 2 : ℝ) • quadrant q ∈ openQuadrant q ∧
      |((1 / 2 : ℝ) • quadrant q) 0| < 1 ∧ |((1 / 2 : ℝ) • quadrant q) 1| < 1 := by
    refine ⟨?_, ?_, ?_⟩
    · constructor <;> fin_cases q <;> simp [quadrant]
    all_goals fin_cases q <;> norm_num [quadrant, abs_lt]
  have hb : Convex ℝ (openQuadrant q ∩ {v : E2 | |v 0| < 1 ∧ |v 1| < 1}) := by
    refine (convex_openQuadrant q).inter ?_
    have : {v : E2 | |v 0| < 1 ∧ |v 1| < 1} =
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).toLinearMap ⁻¹' Ioo (-1) 1 ∩
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).toLinearMap ⁻¹' Ioo (-1) 1 := by
      ext v; simp [abs_lt]
    rw [this]
    exact ((convex_Ioo (-1 : ℝ) 1).linear_preimage _).inter
      ((convex_Ioo (-1 : ℝ) 1).linear_preimage _)
  have hsub : c.chart.symm '' (openQuadrant q ∩ {v : E2 | |v 0| < 1 ∧ |v 1| < 1}) ⊆
      H.complement \ (cornerBox c)ᶜ := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨c.symm_mem_complement (hne v hv.1).1 (hne v hv.1).2, not_not.2 ⟨v, hv.2, rfl⟩⟩
  have hmem := hsub ⟨_, hm, rfl⟩
  constructor
  · intro hy
    have hbox : ∀ {y}, y ∈ room H (cornerBox c)ᶜ (c.chart.symm ((1 / 2 : ℝ) • quadrant q)) →
        y ∈ H.complement ∧ ∃ v, (|v 0| < 1 ∧ |v 1| < 1) ∧ c.chart.symm v = y := fun hy =>
      ⟨(room_subset hy).1, not_not.1 (room_subset hy).2⟩
    have hs : room H (cornerBox c)ᶜ (c.chart.symm ((1 / 2 : ℝ) • quadrant q)) ⊆ c.chart.source :=
      fun y hy => by
        obtain ⟨-, v, -, rfl⟩ := hbox hy
        exact c.symm_mem_source v
    have hq := subset_openQuadrant (isPreconnected_room.image _ (c.chart.continuousOn.mono hs))
      (fun v ⟨y, hy, hyv⟩ => ?_) (q := q) ⟨_, mem_room hmem.1 hmem.2, hinv _⟩ hm.1
      ⟨y, hy, rfl⟩
    · obtain ⟨-, v, hv, rfl⟩ := hbox hy
      exact ⟨v, hinv v ▸ hq, hv, rfl⟩
    · subst hyv
      exact ⟨fun h0 => (hbox hy).1 (.inr ((c.beta_iff y (hs hy)).2 h0)),
        fun h1 => (hbox hy).1 (.inl ((c.alpha_iff y (hs hy)).2 h1))⟩
  · rintro ⟨v, hv, hv', rfl⟩
    exact subset_room (hb.isPreconnected.image _ c.continuous_symm.continuousOn) hsub ⟨_, hm, rfl⟩
      (mem_room hmem.1 hmem.2) ⟨v, ⟨hv, hv'⟩, rfl⟩

/-- The rooms of the open square at a crossing reach the axes next to them. -/
theorem mem_closure_room_cornerBox {p : S} (c : H.CrossingChart o p) {q : Fin 4} {v : E2}
    (hv : ∀ i, 0 ≤ v i * quadrant q i) (hv' : |v 0| < 1 ∧ |v 1| < 1) :
    c.chart.symm v ∈
      closure (room H (cornerBox c)ᶜ (c.chart.symm ((1 / 2 : ℝ) • quadrant q))) := by
  have ht : Tendsto (fun s : ℝ => v + s • quadrant q) (𝓝[>] 0) (𝓝 v) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 v (by simp))
  have ho : IsOpen {v : E2 | |v 0| < 1 ∧ |v 1| < 1} :=
    (isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 1)) continuous_const)
  refine mem_closure_of_tendsto ((c.continuous_symm.tendsto v).comp ht) ?_
  filter_upwards [ht.eventually (ho.eventually_mem hv'), self_mem_nhdsWithin] with s hs hs0
  have hs0' : (0 : ℝ) < s := hs0
  have hq : ∀ i : Fin 2, quadrant q i * quadrant q i = 1 := fun i => by
    fin_cases q <;> fin_cases i <;> simp [quadrant]
  have key : ∀ i : Fin 2, 0 < (v + s • quadrant q) i * quadrant q i := fun i => by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, mul_assoc, hq, mul_one]
    linarith [hv i]
  exact (mem_room_cornerBox c).2 ⟨_, ⟨key 0, key 1⟩, hs, rfl⟩

variable [T2Space S]

/-- A room stays connected without a square at a corner. -/
theorem isPreconnected_room_diff {p : S} (c : H.CrossingChart o p)
    (hc : Disjoint c.chart.source E) (q : Fin 4) :
    IsPreconnected (room H E z \ c.chart.symm '' cornerSquare q) := by
  have hinj : Injective c.chart.symm := fun v v' h => by
    rw [← c.chart.right_inv (c.mem_target v), h, c.chart.right_inv (c.mem_target v')]
  have hne : ∀ v ∈ openQuadrant q, v 0 ≠ 0 ∧ v 1 ≠ 0 := fun v hv =>
    ⟨fun h => by simp [openQuadrant, h] at hv, fun h => by simp [openQuadrant, h] at hv⟩
  have hL : IsPreconnected (c.chart.symm '' openQuadrant q) :=
    (convex_openQuadrant q).isPreconnected.image _ c.continuous_symm.continuousOn
  have hLs : c.chart.symm '' openQuadrant q ⊆ H.complement \ E := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨c.symm_mem_complement (hne v hv).1 (hne v hv).2,
      Set.disjoint_left.1 hc (c.symm_mem_source v)⟩
  refine Canon.isPreconnected_diff isPreconnected_room
    (c.chart.isOpen_image_symm_of_subset_target (isOpen_openQuadrant q) fun v _ => c.mem_target v)
    ((isCompact_cornerSquare q).image c.continuous_symm).isClosed ?_ ?_
  · rintro _ ⟨⟨v, hv, rfl⟩, hvz⟩
    refine ⟨v, ?_, rfl⟩
    have hvc := (room_subset hvz).1
    have h : ∀ i : Fin 2, v i ≠ 0 → 0 < v i * quadrant q i := fun i hi =>
      lt_of_le_of_ne (hv i).1 (mul_ne_zero hi
        (by fin_cases q <;> fin_cases i <;> simp [quadrant])).symm
    refine ⟨h 0 fun h0 => hvc (.inr ?_), h 1 fun h1 => hvc (.inl ?_)⟩
    · exact (c.beta_iff _ (c.symm_mem_source v)).2 (by rwa [c.chart.right_inv (c.mem_target v)])
    · exact (c.alpha_iff _ (c.symm_mem_source v)).2 (by rwa [c.chart.right_inv (c.mem_target v)])
  · rcases (c.chart.symm '' openQuadrant q ∩ room H E z).eq_empty_or_nonempty with he | ⟨y, hy, hyz⟩
    · simp [he, isPreconnected_empty]
    rw [inter_eq_left.2 (subset_room hL hLs hy hyz), ← Set.image_sdiff hinj]
    refine IsPreconnected.image ?_ _ c.continuous_symm.continuousOn
    convert isPreconnected_openQuadrant_diff q using 1
    ext v
    simp only [Set.mem_sdiff, cornerSquare, mem_ofPred_eq, Fin.forall_fin_two, mem_Icc]
    refine and_congr_right fun hv => not_congr ?_
    have hq : ∀ i : Fin 2, |quadrant q i| = 1 := fun i => by
      fin_cases q <;> fin_cases i <;> simp [quadrant]
    have habs : ∀ i : Fin 2, 0 < v i * quadrant q i → |v i| = v i * quadrant q i := fun i hi => by
      rw [← mul_one |v i|, ← hq i, ← abs_mul, abs_of_pos hi]
    rw [habs 0 hv.1, habs 1 hv.2]
    exact and_congr (and_iff_right hv.1.le) (and_iff_right hv.2.le)

/-- The closed tip of the finger. -/
def closedTip (c : H.FingerChart o) : Set S :=
  c.chart.symm '' {v | 1 ≤ v 1 ∧ v 1 ≤ fingerProfile (v 0)}

/-- The closed tip is closed. -/
theorem isClosed_closedTip (c : H.FingerChart o) : IsClosed (closedTip c) := by
  refine (IsCompact.image (Metric.isCompact_of_isClosed_isBounded ?_
    ((Metric.isBounded_closedBall (x := (0 : E2)) (r := 4)).subset fun v hv => ?_))
      c.continuous_symm).isClosed
  · exact (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ 1)
        (continuous_fingerProfile.comp (PiLp.continuous_apply 2 _ 0)))
  · obtain ⟨h1, h2⟩ := hv
    have h3 := (h1.trans h2).trans (fingerProfile_mem_Icc (v 0)).2
    have h4 := h2.trans (fingerProfile_le_two _)
    rw [le_max_iff] at h3
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_le_left (by norm_num), Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    rcases h3 with h3 | h3 <;> nlinarith

/-- **After a finger the rest of a room is still one room**: the room less its part in the strip and
the tip. -/
theorem diff_subset_room_of_fingered {c : H.FingerChart o} (hf : c.IsFingered H') {D : Set S}
    (hD : IsPreconnected (room H E z \ D))
    (hstrip : ∀ v : E2, v 1 ∈ Ioo 0 1 → c.chart.symm v ∈ room H E z → c.chart.symm v ∈ D)
    (hup : ∀ v : E2, 1 < v 1 → c.chart.symm v ∈ room H E z \ D) :
    (room H E z \ D) \ closedTip c ⊆ room H' E (c.chart.symm !₂[0, 3]) := by
  have hL : c.chart.symm '' {v | 1 < v 1} ⊆ room H E z \ D := by
    rintro _ ⟨v, hv, rfl⟩
    exact hup v hv
  have hmem : c.chart.symm !₂[0, 3] ∈ (room H E z \ D) \ closedTip c := by
    refine ⟨hup _ (by simp), fun ⟨v, hv, he⟩ => ?_⟩
    have := congrArg c.chart he
    rw [c.apply_symm, c.apply_symm] at this
    subst this
    have h2 := hv.2.trans (fingerProfile_le_two _)
    norm_num at h2
  have hsub : (room H E z \ D) \ closedTip c ⊆ H'.complement \ E := by
    rintro q ⟨⟨hq, hqD⟩, hqt⟩
    refine ⟨?_, (room_subset hq).2⟩
    by_cases hqs : q ∈ c.chart.source
    · obtain ⟨h0, h1⟩ := (c.mem_complement_iff' hqs).1 (room_subset hq).1
      refine (hf.mem_complement_iff hqs).2 ⟨h1, fun he => ?_⟩
      have hp := (fingerProfile_mem_Icc (c.chart q 0)).1
      rcases lt_or_gt_of_ne h1 with h | h
      · refine hqD ?_
        rw [← c.chart.left_inv hqs] at hq ⊢
        exact hstrip _ ⟨lt_of_le_of_ne (he ▸ hp) h0.symm, h⟩ hq
      · exact hqt ⟨c.chart q, ⟨h.le, he.le⟩, c.chart.left_inv hqs⟩
    · exact (hf.mem_complement_iff_of_notMem hqs).2 (room_subset hq).1
  refine subset_room (Canon.isPreconnected_diff hD (L := c.chart.symm '' {v | 1 < v 1})
    (c.isOpenEmbedding_symm.isOpenMap _ (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)))
    (isClosed_closedTip c) ?_ ?_) hsub hmem (mem_room (hsub hmem).1 (hsub hmem).2)
  · rintro _ ⟨⟨v, hv, rfl⟩, hvz⟩
    refine ⟨v, lt_of_le_of_ne hv.1 fun he => ?_, rfl⟩
    refine ((c.mem_complement_iff' (c.symm_mem_source v)).1 (room_subset hvz.1).1).2 ?_
    rw [c.apply_symm, ← he]
  · rw [inter_eq_left.2 hL]
    convert isPreconnected_above.image _ c.continuous_symm.continuousOn using 1
    rw [closedTip, ← Set.image_sdiff c.isOpenEmbedding_symm.injective]
    congr 1
    ext v
    simp only [Set.mem_sdiff, mem_ofPred_eq, not_and, not_le]
    exact and_congr_right fun hv => ⟨fun h => h hv.le, fun h _ => h⟩

end FurtherProofs.BorderedSlides
