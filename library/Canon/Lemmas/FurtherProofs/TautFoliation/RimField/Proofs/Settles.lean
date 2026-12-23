/-
A flow with a clock that runs down off its discs settles when it is changed near them.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Flow

/-!
# Flows with a clock

A clock of a flow with discs across it is a continuous function that falls along every orbit as long
as the orbit does not come to a disc.  On a compact manifold every orbit then comes to a disc.  When
the functions by which the model turns have their zeros close together on the unit circle, the
orbits of the changed flow settle; how close depends on the discs and the clock, not on the field.

## Main definitions

* `RimField.lenses`, `RimField.FlowDiscs.lens`: a neighbourhood of the open discs;
* `RimField.FlowDiscs.IsClock`: the clocks.

## Main results

* `RimField.FlowDiscs.IsClock.exists_hit`: every orbit comes to the lenses;
* `RimField.FlowDiscs.IsClock.exists_settles`: the changed flow settles, in both directions of time.
-/

noncomputable section

open Set Filter Topology Complex
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] {N : ℕ}

/-- The open discs of radius one in given charts, thickened to lenses. -/
def lenses (χ : Fin N → OpenPartialHomeomorph M Space) (δ : ℝ) : Set M := ⋃ i,
  {x ∈ (χ i).source | χ i x 0 ^ 2 + χ i x 1 ^ 2 + (2 / δ * χ i x 2) ^ 2 < 1}

omit [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] in
theorem isOpen_lenses (χ : Fin N → OpenPartialHomeomorph M Space) (δ : ℝ) :
    IsOpen (lenses χ δ) := by
  refine isOpen_iUnion fun i => ?_
  have hc : ∀ l, Continuous fun y : Space => y l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous
  exact (χ i).isOpen_inter_preimage (s := {y | y 0 ^ 2 + y 1 ^ 2 + (2 / δ * y 2) ^ 2 < 1})
    (isOpen_lt ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((continuous_const.mul (hc 2)).pow 2))
      continuous_const)

namespace FlowDiscs

variable (D : FlowDiscs M N)

/-- The lenses about the discs of a flow. -/
abbrev lens : Set M := lenses D.chart D.halfHeight

/-- A continuous function that falls along the orbits while they stay off the lenses. -/
structure IsClock (G : M → ℝ) : Prop where
  continuous : Continuous G
  lt : ∀ x t, 0 < t → (∀ s ∈ Icc 0 t, D.flow s x ∉ D.lens) → G (D.flow t x) < G x

/-- The points of a chart at a given height. -/
def column (i : Fin N) (t : ℝ) (z : ℂ) : M := (D.chart i).symm !₂[z.re, z.im, t]

theorem column_mem (i : Fin N) {t : ℝ} (ht : |t| ≤ D.halfHeight) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    (!₂[z.re, z.im, t] : Space) ∈ (D.chart i).target := by
  refine D.disc_subset i ⟨?_, by simpa using ht⟩
  have h1 : ‖z‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [← normSq_eq_norm_sq, normSq_apply] at h1
  simpa [sq] using by linarith

theorem continuousOn_column (i : Fin N) {t : ℝ} (ht : |t| ≤ D.halfHeight) :
    ContinuousOn (D.column i t) (Metric.closedBall 0 2) :=
  (D.chart i).continuousOn_symm.comp (f := fun z : ℂ => (!₂[z.re, z.im, t] : Space))
    (by fun_prop) fun _ hz => D.column_mem i ht (mem_closedBall_zero_iff.1 hz)

/-- Beside its disc a chart does not meet the lenses. -/
theorem column_notMem_lens (i : Fin N) {t : ℝ} (ht : |t| ≤ D.halfHeight) {z : ℂ} (hz : ‖z‖ ≤ 2)
    (hz1 : 1 ≤ ‖z‖) : D.column i t z ∉ D.lens := fun hl => by
  obtain ⟨j, hj, hlt⟩ := mem_iUnion.1 hl
  have hm := D.column_mem i ht hz
  obtain rfl : j = i := by
    by_contra hne
    exact disjoint_left.1 (D.disjoint hne) hj ((D.chart i).map_target hm)
  rw [column, (D.chart j).right_inv hm] at hlt
  have h1 : 1 ≤ ‖z‖ ^ 2 := one_le_pow₀ hz1
  rw [← normSq_eq_norm_sq, normSq_apply] at h1
  have h2 : z.re ^ 2 + z.im ^ 2 + (2 / D.halfHeight * t) ^ 2 < 1 := hlt
  nlinarith [sq_nonneg (2 / D.halfHeight * t)]

/-- In a chart the orbits of the flow are vertical lines. -/
theorem flow_column [T2Space M] (i : Fin N) {a b : ℝ} (ha : -D.halfHeight ≤ a) (hab : a ≤ b)
    (hb : b ≤ D.halfHeight) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    D.flow (b - a) (D.column i a z) = D.column i b z := by
  have h : ∀ τ : ℝ, (!₂[z.re, z.im, 0] + τ • EuclideanSpace.single 2 1 : Space) =
      !₂[z.re, z.im, τ] := fun τ => by
    ext l
    fin_cases l <;> simp
  refine (congrArg (fun y => D.flow (b - a) ((D.chart i).symm y)) (h a).symm).trans
    ((flow_symm (D.chart_mem i) D.contMDiff_field D.isFlow
      (W := fun _ => EuclideanSpace.single 2 1) (D.vertical i)
      (g := fun τ => !₂[z.re, z.im, 0] + τ • EuclideanSpace.single 2 1)
      (fun τ => (((hasDerivAt_id τ).smul_const _).const_add _).congr_deriv (one_smul ℝ _)) hab
      fun τ hτ => ?_).trans (congrArg (D.chart i).symm (h b)))
  rw [h]
  exact D.column_mem i (abs_le.2 ⟨ha.trans hτ.1, hτ.2.trans hb⟩) hz

theorem lens_reverse : D.reverse.lens = D.lens := by
  refine iUnion_congr fun i => ?_
  ext x
  show x ∈ (D.chart i).source ∧ flip (D.chart i x) 0 ^ 2 + flip (D.chart i x) 1 ^ 2 +
    (2 / D.halfHeight * flip (D.chart i x) 2) ^ 2 < 1 ↔ _
  simp [flip]

namespace IsClock

variable {D} {G : M → ℝ} (h : D.IsClock G)

include h

theorem le {x : M} {t : ℝ} (ht : 0 ≤ t) (hx : ∀ s ∈ Icc 0 t, D.flow s x ∉ D.lens) :
    G (D.flow t x) ≤ G x := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [D.isFlow.map_zero]
  · exact (h.lt x t ht hx).le

/-- The opposite function is a clock of the reversed flow. -/
theorem reverse : D.reverse.IsClock fun x => -G x where
  continuous := h.continuous.neg
  lt x t ht hx := by
    rw [lens_reverse] at hx
    have h1 := h.lt (D.flow (-t) x) t ht fun s hs => by
      rw [← D.isFlow.map_add]
      have h2 : D.flow (-(t - s)) x ∉ D.lens := hx (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rwa [neg_sub, sub_eq_add_neg] at h2
    rw [← D.isFlow.map_add, add_neg_cancel, D.isFlow.map_zero] at h1
    exact neg_lt_neg h1

/-- **Every orbit comes to the lenses.** -/
theorem exists_hit [CompactSpace M] (x : M) : ∃ t, 0 ≤ t ∧ D.flow t x ∈ D.lens := by
  by_contra! hx
  have hc : ∀ t, Continuous (D.flow t) := fun t =>
    D.isFlow.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  set A : Set M := ⋂ t ∈ Ici (0 : ℝ), D.flow t ⁻¹' D.lensᶜ
  have hA : IsClosed A := isClosed_biInter fun t _ =>
    (isOpen_lenses D.chart D.halfHeight).isClosed_compl.preimage (hc t)
  obtain ⟨y, hy, hmin⟩ := hA.isCompact.exists_isMinOn ⟨x, mem_iInter₂.2 hx⟩
    h.continuous.continuousOn
  have hy' : ∀ t, 0 ≤ t → D.flow t y ∉ D.lens := mem_iInter₂.1 hy
  refine (h.lt y 1 one_pos fun s hs => hy' s hs.1).not_ge (hmin (mem_iInter₂.2 fun t ht => ?_))
  show D.flow t (D.flow 1 y) ∉ D.lens
  rw [← D.isFlow.map_add]
  exact hy' _ (add_nonneg ht zero_le_one)

/-- Beside its disc the clock falls on the way up through a chart, also if the orbit is moved a
little. -/
theorem exists_modulus [T2Space M] : ∃ κ > 0, ∃ a > 0, ∀ i, ∀ u v : ℂ, ‖u‖ ≤ 2 → ‖v‖ ≤ 2 →
    1 ≤ ‖v‖ → dist u v < a →
      G (D.column i D.halfHeight u) + κ ≤ G (D.column i (-D.halfHeight) v) := by
  have hδ := D.halfHeight_pos
  have hup : |D.halfHeight| ≤ D.halfHeight := (abs_of_pos hδ).le
  have hdown : |(-D.halfHeight)| ≤ D.halfHeight := (abs_neg _).trans_le hup
  have hκ : ∀ i, ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ v : ℂ, ‖v‖ ≤ 2 → 1 ≤ ‖v‖ →
      G (D.column i D.halfHeight v) + 2 * κ ≤ G (D.column i (-D.halfHeight) v) := fun i => by
    have hK : IsCompact {v : ℂ | v ∈ Metric.closedBall 0 2 ∧ 1 ≤ ‖v‖} :=
      (isCompact_closedBall 0 2).inter_right (isClosed_le continuous_const continuous_norm)
    obtain ⟨m, hm, hmin⟩ := hK.exists_forall_le' (f := fun v => G (D.column i (-D.halfHeight) v) -
        G (D.column i D.halfHeight v)) (a := 0)
      (((h.continuous.comp_continuousOn (D.continuousOn_column i hdown)).sub
        (h.continuous.comp_continuousOn (D.continuousOn_column i hup))).mono fun v hv => hv.1)
      fun v hv => by
        have hv2 := mem_closedBall_zero_iff.1 hv.1
        have h1 := h.lt (D.column i (-D.halfHeight) v) (D.halfHeight - -D.halfHeight) (by linarith)
          fun s hs => by
            have h2 := D.flow_column i (a := -D.halfHeight) (b := -D.halfHeight + s) le_rfl
              (by linarith [hs.1]) (by linarith [hs.2]) hv2
            rw [add_sub_cancel_left] at h2
            rw [h2]
            exact D.column_notMem_lens i
              (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) hv2 hv.2
        rw [D.flow_column i le_rfl (by linarith) le_rfl hv2] at h1
        exact sub_pos.2 h1
    filter_upwards [Ioo_mem_nhdsGT (half_pos hm)] with κ hκ v hv hv1
    have := hmin v ⟨mem_closedBall_zero_iff.2 hv, hv1⟩
    linarith [hκ.2]
  obtain ⟨κ, hκ, hκ0⟩ := ((eventually_all.2 hκ).and self_mem_nhdsWithin).exists
  have ha : ∀ i, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v : ℂ, ‖u‖ ≤ 2 → ‖v‖ ≤ 2 → dist u v < a →
      G (D.column i D.halfHeight u) ≤ G (D.column i D.halfHeight v) + κ := fun i => by
    obtain ⟨η, hη, h1⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_closedBall (0 : ℂ) 2).uniformContinuousOn_of_continuous
        (h.continuous.comp_continuousOn (D.continuousOn_column i hup))) _ hκ0
    filter_upwards [Ioo_mem_nhdsGT hη] with a ha u v hu hv huv
    have h2 := h1 u (mem_closedBall_zero_iff.2 hu) v (mem_closedBall_zero_iff.2 hv)
      (huv.trans ha.2)
    exact sub_le_iff_le_add'.1 (abs_lt.1 ((Real.dist_eq _ _).symm.trans_lt h2)).2.le
  obtain ⟨a, ha, ha0⟩ := ((eventually_all.2 ha).and self_mem_nhdsWithin).exists
  exact ⟨κ, hκ0, a, ha0, fun i u v hu hv hv1 huv => by
    linarith [ha i u v hu hv huv, hκ i v hv hv1]⟩

end IsClock

end FlowDiscs

namespace FlowBoxes

variable (B : FlowBoxes M N)

/-- In the lenses the field is changed, and their points are nearer to the axis than the threshold
radius. -/
theorem mem_lens_iff {x : M} : x ∈ B.lens ↔ ∃ i, x ∈ (B.chart i).source ∧
    normSq (B.coord i x).1 / B.radius ^ 2 + (B.coord i x).2 ^ 2 < 1 := by
  have hr := B.radius_pos.ne'
  have h : ∀ i, normSq (B.coord i x).1 / B.radius ^ 2 + (B.coord i x).2 ^ 2 =
      B.chart i x 0 ^ 2 + B.chart i x 1 ^ 2 + (2 / B.halfHeight * B.chart i x 2) ^ 2 := fun i => by
    rw [coord, toModel]
    simp [normSq_apply]
    field_simp
  simp only [h]
  exact mem_iUnion

theorem lens_subset_core : B.lens ⊆ B.core := fun x hx => by
  obtain ⟨i, hi, h⟩ := B.mem_lens_iff.1 hx
  refine mem_iUnion.2 ⟨i, hi, ?_⟩
  have h1 := B.isThreshold.one_lt
  have h2 := B.isThreshold.sq_lt
  have h3 : normSq (B.coord i x).1 + B.radius ^ 2 * (B.coord i x).2 ^ 2 < B.radius ^ 2 := by
    have h4 : 0 < B.radius ^ 2 := by positivity
    have h5 := mul_lt_mul_of_pos_left h h4
    rwa [mul_add, mul_one, mul_div_cancel₀ _ h4.ne'] at h5
  have h4 : (B.coord i x).2 ^ 2 ≤ B.radius ^ 2 * (B.coord i x).2 ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h1.le)
  show normSq (B.coord i x).1 + (B.coord i x).2 ^ 2 < _
  linarith

/-- The points of a box in the coordinates of the chart. -/
theorem point_eq_column (i : Fin N) (z : ℂ) (t : ℝ) :
    B.point i (z, t) = B.column i (B.halfHeight / 2 * t) ((B.radius⁻¹ : ℝ) * z) := by
  simp [FlowBoxes.point, FlowDiscs.column, ofModel]

theorem norm_inv_mul_le {z : ℂ} (hz : normSq z ≤ 1 + 2 * B.thickness) :
    ‖((B.radius⁻¹ : ℝ) : ℂ) * z‖ ≤ 2 := by
  have hr1 := B.isThreshold.one_lt
  have hz2 : ‖z‖ ≤ 2 := by
    rw [normSq_eq_norm_sq] at hz
    nlinarith [B.thickness_le_one, norm_nonneg z]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 B.radius_pos)]
  nlinarith [inv_le_one_of_one_le₀ hr1.le, inv_pos.2 B.radius_pos, norm_nonneg z]

variable [T2Space M]

/-- In a box the orbits of the old flow are vertical lines. -/
theorem flow_vertical (i : Fin N) {z : ℂ} {a b : ℝ} (hz : normSq z ≤ 1 + 2 * B.thickness)
    (ha : -2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    B.flow ((b - a) / (2 / B.halfHeight)) (B.point i (z, a)) = B.point i (z, b) := by
  have hδ := B.halfHeight_pos
  have h := B.flow_column i (a := B.halfHeight / 2 * a) (b := B.halfHeight / 2 * b)
    (by nlinarith) (by nlinarith) (by nlinarith) (B.norm_inv_mul_le hz)
  rw [← mul_sub, ← B.point_eq_column, ← B.point_eq_column] at h
  rw [← h]
  congr 1
  field_simp

omit [T2Space M] in
theorem isOpen_core : IsOpen B.core :=
  isOpen_iUnion fun i => (B.continuousOn_coord i).isOpen_inter_preimage (B.chart i).open_source
    (isOpen_lt (contDiff_level.comp contDiff_toPlane).continuous continuous_const)

omit [T2Space M] in
theorem mem_boxes_of_mem_core {x : M} (hx : x ∈ B.core) : x ∈ B.boxes := by
  obtain ⟨i, hi, hl⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨i, _, ⟨B.coord i x, B.mem_box_of_level_le hl.le, rfl⟩, B.point_coord i hi⟩

/-- A point in the closure of the core is a point of a box at low level. -/
theorem exists_of_mem_closure_core {x : M} (hx : x ∈ closure B.core) :
    ∃ i p, level (toPlane p) ≤ 1 + 2 * B.thickness ∧ B.point i p = x := by
  have h : closure B.core ⊆ ⋃ i, B.point i '' {p | level (toPlane p) ≤ 1 + 2 * B.thickness} := by
    refine closure_minimal (fun y hy => ?_)
      (isClosed_iUnion_of_finite fun i => IsCompact.isClosed ?_)
    · obtain ⟨i, hi, hl⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨i, B.coord i y, hl.le, B.point_coord i hi⟩
    · have hc : IsCompact {p : ℂ × ℝ | level (toPlane p) ≤ 1 + 2 * B.thickness} :=
        (isCompact_box B.thickness).of_isClosed_subset
          (isClosed_le (contDiff_level.comp contDiff_toPlane).continuous continuous_const)
          fun p hp => B.mem_box_of_level_le hp
      exact hc.image_of_continuousOn ((B.chart i).continuousOn_symm.comp
        (ofModel B.radius B.halfHeight).continuous.continuousOn fun p hp =>
          B.subset_target i ⟨p, B.mem_box_of_level_le hp, rfl⟩)
  obtain ⟨i, p, hp, hpx⟩ := mem_iUnion.1 (h hx)
  exact ⟨i, p, hp, hpx⟩

/-- **An orbit from outside the boxes comes to one**, if it comes to a lens. -/
theorem exists_enters {x : M} (hx : x ∈ B.outer) (hit : ∃ t, 0 ≤ t ∧ B.flow t x ∈ B.lens) :
    ∃ i p, B.Enters x i p := by
  have hM := B.speed_pos
  have hc : Continuous fun t => B.flow t x :=
    B.isFlow.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  -- a point of a box below its middle is not a starting point
  have hout : ∀ i z h, normSq z ≤ 1 + 2 * B.thickness → -2 ≤ h → h < 0 → x ≠ B.point i (z, h) := by
    rintro i z h hz h1 h2 rfl
    have hb : (z, h) ∈ box B.thickness := ⟨hz, h1, by linarith⟩
    rcases hx with hx | hx
    · exact hx (mem_iUnion.2 ⟨i, _, ⟨_, hb, rfl⟩, rfl⟩)
    · obtain ⟨j, q, ⟨hq2, hq⟩, hqx⟩ := mem_iUnion.1 hx
      have hqb : q ∈ box B.thickness := ⟨hq, by rw [hq2]; norm_num⟩
      obtain rfl : j = i := by
        by_contra hne
        exact disjoint_left.1 (B.disjoint hne) (hqx ▸ B.point_mem_source j hqb)
          (B.point_mem_source i hb)
      have h3 : q = (z, h) := by rw [← B.coord_point j hqb, hqx, B.coord_point j hb]
      rw [h3] at hq2
      linarith [show h = 2 from hq2]
  have hx0 : x ∉ B.core := fun h => by
    rcases hx with hx | hx
    · exact hx (B.mem_boxes_of_mem_core h)
    · exact (B.eventually_notMem_core (.inr (by
        obtain ⟨j, q, hq, hqx⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨j, q, ⟨.inl hq.1, hq.2⟩, hqx⟩))).self_of_nhds h
  -- the first time at which the orbit comes to the core
  set S : Set ℝ := {t | 0 ≤ t ∧ B.flow t x ∈ B.core}
  obtain ⟨t₁, ht₁, hmem⟩ := hit
  have hne : S.Nonempty := ⟨t₁, ht₁, B.lens_subset_core hmem⟩
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
  set t₀ : ℝ := sInf S
  have h0 : 0 ≤ t₀ := le_csInf hne fun t ht => ht.1
  have hnot : ∀ σ ∈ Icc 0 t₀, B.flow σ x ∉ B.core := fun σ hσ h => by
    rcases hσ.2.lt_or_eq with h1 | rfl
    · exact notMem_of_lt_csInf h1 hbdd ⟨hσ.1, h⟩
    · have h1 : 0 < t₀ := h0.lt_of_ne fun h2 => hx0 (by rwa [← h2, B.isFlow.map_zero] at h)
      obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1
        (hc.continuousAt.eventually (B.isOpen_core.mem_nhds h))
      have h3 : max 0 (t₀ - η / 2) < t₀ := max_lt h1 (by linarith)
      refine notMem_of_lt_csInf h3 hbdd ⟨le_max_left _ _, h2 ?_⟩
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
      linarith [le_max_right 0 (t₀ - η / 2)]
  obtain ⟨i, p, hp, hpx⟩ := B.exists_of_mem_closure_core
    (map_mem_closure hc (csInf_mem_closure hne hbdd) fun t ht => ht.2)
  have hpb := B.mem_box_of_level_le hp
  have hlev : 1 + 2 * B.thickness ≤ level (toPlane p) := not_lt.1 fun h =>
    hnot t₀ ⟨h0, le_rfl⟩ (hpx ▸ (B.point_mem_core_iff i hpb).2 h)
  have hneg : p.2 < 0 := by
    by_contra! h
    have h2 : p.2 < 2 := by
      have h3 : normSq p.1 + p.2 ^ 2 ≤ 1 + 2 * B.thickness := hp
      nlinarith [normSq_nonneg p.1, B.thickness_le_one]
    obtain ⟨t, ht, htlt⟩ := exists_lt_of_csInf_lt hne
      (show t₀ < t₀ + (2 - p.2) / (2 / B.halfHeight) from
        lt_add_of_pos_right _ (div_pos (by linarith) hM))
    have h4 : t₀ ≤ t := csInf_le hbdd ht
    have h5 : 2 / B.halfHeight * (t - t₀) ≤ 2 - p.2 :=
      (le_div_iff₀' hM).1 (by linarith)
    have h6 : 0 ≤ 2 / B.halfHeight * (t - t₀) := mul_nonneg hM.le (by linarith)
    have h7 := B.flow_vertical i (z := p.1) (a := p.2) (b := p.2 + 2 / B.halfHeight * (t - t₀))
      hpb.1 hpb.2.1 (by linarith) (by linarith)
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hM.ne', hpx, ← B.isFlow.map_add,
      sub_add_cancel] at h7
    refine ((B.point_mem_core_iff i (p := (p.1, p.2 + 2 / B.halfHeight * (t - t₀)))
      ⟨hpb.1, by linarith [hpb.2.1], by linarith⟩).1 (h7 ▸ ht.2)).not_ge (hlev.trans ?_)
    show normSq p.1 + p.2 ^ 2 ≤ normSq p.1 + (p.2 + 2 / B.halfHeight * (t - t₀)) ^ 2
    nlinarith
  -- before it came to the core it was at the bottom
  set u : ℝ := (p.2 - -2) / (2 / B.halfHeight)
  have hu : B.flow u (B.point i (p.1, -2)) = B.flow t₀ x :=
    hpx ▸ B.flow_vertical i hpb.1 le_rfl hpb.2.1 (by linarith)
  have hback : B.flow (t₀ - u) x = B.point i (p.1, -2) := by
    rw [sub_eq_neg_add, B.isFlow.map_add, ← hu, ← B.isFlow.map_add, neg_add_cancel,
      B.isFlow.map_zero]
  have hut : u ≤ t₀ := by
    by_contra! h
    have h1 : 0 ≤ 2 / B.halfHeight * t₀ := mul_nonneg hM.le h0
    have h2 : 2 / B.halfHeight * t₀ ≤ p.2 - -2 := ((lt_div_iff₀' hM).1 h).le
    refine hout i p.1 (p.2 - 2 / B.halfHeight * t₀) hpb.1 (by linarith) (by linarith) ?_
    have h3 := B.flow_vertical i (z := p.1) (a := p.2 - 2 / B.halfHeight * t₀) (b := p.2)
      hpb.1 (by linarith) (by linarith) (by linarith)
    rw [sub_sub_cancel, mul_div_cancel_left₀ _ hM.ne', hpx] at h3
    have h4 := congrArg (B.flow (-t₀)) h3
    rwa [← B.isFlow.map_add, ← B.isFlow.map_add, neg_add_cancel, B.isFlow.map_zero,
      B.isFlow.map_zero, eq_comm] at h4
  have hu0 : 0 ≤ u := div_nonneg (by linarith [hpb.2.1]) hM.le
  exact ⟨i, (p.1, -2), rfl, hpb.1, t₀ - u, by linarith, hback, fun σ hσ =>
    hnot σ ⟨hσ.1, by linarith [hσ.2]⟩⟩

omit [T2Space M] in
/-- **No orbit passes for ever** if a clock falls by a fixed amount from the bottom to the top of a
box beside its disc, also if the orbit is moved within an arc. -/
theorem not_passes [CompactSpace M] {G : M → ℝ} (hG : B.IsClock G) {κ : ℝ} (hκ : 0 < κ)
    (harc : ∀ i z w, normSq z ≤ 1 + 2 * B.thickness → ‖w‖ = ‖z‖ → B.radius < ‖z‖ →
      w / (‖w‖ : ℂ) ∈ arc (B.turning i) (z / (‖z‖ : ℂ)) →
        G (B.point i (w, 2)) + κ ≤ G (B.point i (z, -2))) (f : ℕ → M) :
    ¬∀ k, B.Passes (f k) (f (k + 1)) := fun hf => by
  have hstep : ∀ k, G (f (k + 1)) + κ ≤ G (f k) := fun k => by
    obtain ⟨i, ⟨z, _⟩, ⟨w, _⟩, ⟨rfl, hz, s, hs, hsx, hcore⟩, hr, rfl, hwz, hw, hy⟩ := hf k
    rw [hy]
    refine (harc i z w hz hwz hr hw).trans ?_
    rw [← hsx]
    exact hG.le hs fun σ hσ h => hcore σ hσ (B.lens_subset_core h)
  have hall : ∀ k : ℕ, G (f k) + k * κ ≤ G (f 0) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      linarith [hstep k]
  obtain ⟨C, hC⟩ := (isCompact_univ (X := M)).exists_bound_of_continuousOn
    hG.continuous.continuousOn
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * C / κ)
  rw [div_lt_iff₀ hκ] at hk
  linarith [hall k, (abs_le.1 (hC (f k) (mem_univ _))).1, (abs_le.1 (hC (f 0) (mem_univ _))).2]

end FlowBoxes

namespace FlowDiscs.IsClock

variable {D : FlowDiscs M N} {G : M → ℝ} [T2Space M] [CompactSpace M]

/-- The changed flow settles in the future, if the arcs between the zeros are short. -/
theorem exists_settles_atTop (h : D.IsClock G) : ∃ a > 0, ∀ B : FlowBoxes M N, B.chart = D.chart →
    B.halfHeight = D.halfHeight → B.IsClock G →
      (∀ i w, ‖w‖ = 1 → arc (B.turning i) w ⊆ Metric.ball w a) → B.Settles := by
  obtain ⟨κ, hκ, a, ha, hmod⟩ := h.exists_modulus
  refine ⟨a / 2, half_pos ha, fun B hB hBδ hG harc =>
    ⟨fun x hx => B.exists_enters hx (hG.exists_hit x),
      B.not_passes hG hκ fun i z w hz hwz hr hw => ?_⟩⟩
  have hc : B.column = D.column := by
    funext i t z
    rw [column, column, hB]
  have hr1 := B.isThreshold.one_lt
  have hz1 : 0 < ‖z‖ := by linarith
  have hn : ‖((B.radius⁻¹ : ℝ) : ℂ) * z‖ = B.radius⁻¹ * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 B.radius_pos)]
  have h2 := inv_le_one_of_one_le₀ hr1.le
  rw [B.point_eq_column, B.point_eq_column, hc, div_mul_cancel₀ _ two_ne_zero,
    show B.halfHeight / 2 * -2 = -B.halfHeight by ring, hBδ]
  refine hmod i _ _ (B.norm_inv_mul_le (by rwa [normSq_eq_norm_sq, hwz, ← normSq_eq_norm_sq]))
    (B.norm_inv_mul_le hz) ?_ ?_
  · rw [hn, inv_mul_eq_div, one_le_div B.radius_pos]
    exact hr.le
  · have h1 := Metric.mem_ball.1 (harc i _ (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self hz1.ne']) hw)
    rw [hwz, dist_eq_norm, ← sub_div, norm_div, Complex.norm_real, norm_norm,
      div_lt_iff₀ hz1] at h1
    rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 B.radius_pos)]
    have h3 : ‖z‖ ≤ 2 := by
      rw [normSq_eq_norm_sq] at hz
      nlinarith [B.thickness_le_one]
    nlinarith [norm_nonneg (w - z)]

/-- **The changed flow settles**, in both directions of time, if the arcs between the zeros on the
rims are short. -/
theorem exists_settles (h : D.IsClock G) : ∃ a > 0, ∀ B : FlowBoxes M N, B.chart = D.chart →
    B.halfHeight = D.halfHeight → B.IsClock G →
      (∀ i w, ‖w‖ = 1 → arc (B.turning i) w ⊆ Metric.ball w a) →
        B.Settles ∧ B.reverse.Settles := by
  obtain ⟨a, ha, h1⟩ := h.exists_settles_atTop
  obtain ⟨b, hb, h2⟩ := h.reverse.exists_settles_atTop
  refine ⟨min a b, lt_min ha hb, fun B hB hBδ hG harc => ⟨h1 B hB hBδ hG fun i w hw =>
    (harc i w hw).trans (Metric.ball_subset_ball (min_le_left _ _)), h2 B.reverse (by
      funext i
      show flipChart (B.chart i) = flipChart (D.chart i)
      rw [hB]) hBδ hG.reverse fun i w hw => ?_⟩⟩
  have h3 : arc (B.reverse.turning i) w = arc (B.turning i) w := by
    show connectedComponentIn {v | ‖v‖ = 1 ∧ (-B.turning i v = 0 ↔ -B.turning i w = 0)} w = _
    simp only [neg_eq_zero]
    rfl
  rw [h3]
  exact (harc i w hw).trans (Metric.ball_subset_ball (min_le_right _ _))

end FlowDiscs.IsClock

end FurtherProofs.TautFoliation.RimField

end
