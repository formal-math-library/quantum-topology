/-
The boundary of the complement of a lens is projected and collapsed to the surface under the lens.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.HoleContraction
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensBoundary

/-!
# The collapse of a lens

The boundary of the complement of a lens consists of two copies of the part of the surface above a
level of the height and of an edge between them. The orbits of the collar project it to the surface.
The upper copy can also be collapsed to the minimum of the height, as the rest of the surface
contracts to this point. This map is defined on the complement of the lens above a core.

## Main results

* `FurtherProofs.FloerNaturality.SideReading.Lens.exists_foot`: the feet of all orbits through the
  surface;
* `FurtherProofs.FloerNaturality.SideReading.Lens.IsCore.exists_collapseMap`: the collapse of the
  complement of the lens above a core;
* `FurtherProofs.FloerNaturality.SideReading.Lens.exists_collapse`: projection and collapse of its
  boundary.
-/

noncomputable section

open CategoryTheory Set Filter Function Canon FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality

/-- Near `1` a fold is above the level `1 / 2`. -/
theorem IsFold.half_lt_apply {a : ℝ → ℝ} (ha : IsFold a) {s : ℝ} (hs : s ∈ Ioo (1 / 2) (3 / 2)) :
    1 / 2 < a s := by
  have key : ∀ r, 1 / 2 < r → r ≤ 1 → 1 / 2 < a r := fun r h0 h1 => by
    have := ha.strictMonoOn (mem_Iic.2 (by norm_num)) (mem_Iic.2 h1) h0
    rwa [ha.apply_of_le _ le_rfl] at this
  rcases le_total s 1 with h | h
  · exact key s hs.1 h
  · rw [← ha.apply_two_sub]
    exact key _ (by linarith [hs.2]) (by linarith)

namespace SideReading.Lens

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {V : BasedSide X} {R : SideReading S T} (L : R.Lens V)

open IsFlowCut

/-- **The feet** on the surface of all orbits that meet it. -/
theorem exists_foot : ∃ g : X.carrier → R.surface V, ContinuousOn g (crossed L.flow L.time) ∧
    ∀ x ∈ crossed L.flow L.time, R.incl V (g x) = L.flow (-crossTime L.flow L.time x) x := by
  have hcut := L.isCollared.isOrdered.splitting.cut
  have hΦ := L.isCollared.isFlowOf
  have h : ∀ x, ∃ y, x ∈ crossed L.flow L.time →
      R.incl V y = L.flow (-crossTime L.flow L.time x) x := fun x => by
    by_cases hx : x ∈ crossed L.flow L.time
    · obtain ⟨y, hy⟩ := L.exists_incl_eq (apply_crossTime hx)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨(R.surface V).point, fun h => absurd h hx⟩
  choose g hg using h
  refine ⟨g, ?_, hg⟩
  rw [(R.isSmoothEmbedding V).isEmbedding.continuousOn_iff]
  refine ContinuousOn.congr (fun x hx => ?_) hg
  exact (hΦ.continuous.continuousAt.comp (ContinuousAt.prodMk
    (hcut.contMDiffAt_crossTime hΦ hx).2.continuousAt.neg continuousAt_id)).continuousWithinAt

variable {L} {a : X.carrier → ℝ}

/-- Off the core the orbits meet the surface, but for those far above it. -/
theorem IsCore.mem_crossed (ha : L.IsCore a) {x : X.carrier} (h : 0 ≤ a x) (ht : L.time x ≤ 16) :
    x ∈ crossed L.flow L.time := by
  have hs := L.isCollared.isOrdered.splitting
  have hΦ := L.isCollared.isFlowOf
  have hc := L.contMDiff_time
  rcases le_or_gt 0 (L.time x) with h0 | h0
  · exact ⟨_, L.isCollared.apply_foot x ⟨by linarith, ht⟩⟩
  by_contra hx
  have hlow := mem_lowSpine_of_notMem_crossed hs.cut hΦ h0.le hx
  obtain ⟨p, hp, hlim⟩ := exists_tendsto_atTop_of_strictMono hΦ.continuous hΦ.map_add
    hc.continuous L.isCollared.isOrdered.morse.finite_setOf_isCriticalPoint
    (fun _ hp => hs.pseudoGradient.flow_eq_self hΦ hp)
    (fun _ hy => hs.pseudoGradient.strictMono_height hΦ hc hy) x
  have h1 : L.time p ≤ 0 := le_of_tendsto' ((hc.continuous.tendsto p).comp hlim)
    fun t => (hlow t).le
  have h2 : a p < 0 := (ha.isSplitting.neg_iff p hp).2 ((hs.neg_iff p hp).1
    (h1.lt_of_ne (hs.cut.ne_zero_of_field_eq_zero (hs.pseudoGradient.eq_zero p hp))))
  refine h2.not_ge (ge_of_tendsto ((ha.isSplitting.cut.contMDiff.continuous.tendsto p).comp hlim)
    ((eventually_gt_atTop 0).mono fun t ht => ?_))
  exact (ha.isSplitting.cut.pos_of_lt hΦ (s := 0) (by rwa [hΦ.map_zero]) ht).le

/-- **The collapse** of the complement of a lens above a core: points near the surface go to their
feet, points above the edge of the lens to the minimum of the height. -/
theorem IsCore.exists_collapseMap (ha : L.IsCore a) : ∃ c : X.carrier → R.surface V,
    ContinuousOn c (closure L.side.carrier ∩ {x | 0 ≤ a x}) ∧
    (∀ x, a x = 0 → ∃ t, L.flow t x = R.incl V (c x)) ∧ ∀ x, ∀ t ∈ Icc (-4 : ℝ) 4,
      (t ≤ L.height x + 1 / 2 → c (L.flow t (R.incl V x)) = x) ∧
      (L.height x + 1 < t → c (L.flow t (R.incl V x)) = L.centre) ∧
      (L.height x ≤ -1 / 2 → L.height (c (L.flow t (R.incl V x))) ≤ -1 / 2) := by
  have hs := L.isCollared.isOrdered.splitting
  have hΦ := L.isCollared.isFlowOf
  have hec := L.isLensHeight.isMorseFunction.1.continuous
  have htc := L.contMDiff_time.continuous
  obtain ⟨g, hgc, hg⟩ := L.exists_foot
  obtain ⟨h, h0, h1, -, hh⟩ := L.isLensHeight.exists_contraction
  set K := crossed L.flow L.time
  set r := crossTime L.flow L.time
  have hr : ∀ x, L.time x ∈ Icc (-16 : ℝ) 16 → r x = L.time x := fun x hx =>
    hs.cut.crossTime_eq hΦ (L.isCollared.apply_foot x hx)
  have hflow : ∀ x ∈ K, L.flow (r x) (R.incl V (g x)) = x := fun x hx => by
    rw [hg x hx, hΦ.apply_neg]
  let u : X.carrier → ℝ := fun x => r x - L.height (g x)
  have huc : ContinuousOn u K := ContinuousOn.sub (fun x hx =>
    (hs.cut.contMDiffAt_crossTime hΦ hx).2.continuousAt.continuousWithinAt)
      (hec.comp_continuousOn hgc)
  let θ : ℝ → ℝ := fun s => max 0 (min 1 (2 * s - 1))
  have hθ : Continuous θ := by fun_prop
  have hθ0 : ∀ s ≤ 1 / 2, θ s = 0 := fun s h => max_eq_left (min_le_of_right_le (by linarith))
  have hθ1 : θ 1 = 1 := by norm_num [θ]
  classical
  let c : X.carrier → R.surface V := fun x =>
    if L.time x ≤ 8 ∧ u x ≤ 1 then h (θ (u x), g x) else L.centre
  have hc0 : ∀ x, L.time x ≤ 8 → u x ≤ 1 / 2 → c x = g x := fun x h2 h3 => by
    show (if _ then _ else _) = _
    rw [if_pos ⟨h2, by linarith⟩, hθ0 _ h3, h0]
  have hc1 : ∀ x, 1 < u x → c x = L.centre := fun x h2 => if_neg fun h3 => h2.not_ge h3.2
  -- where the contraction ends, the points off the lens are below its edge
  have hedge : ∀ x ∈ closure L.side.carrier, x ∈ K → u x = 1 → L.height (g x) ≤ -1 / 2 := by
    intro x hx hxK hux
    by_contra! hlt
    have hK := (hs.cut.contMDiffAt_crossTime hΦ hxK).1
    have h2 := (L.isFold.contDiff.continuous.continuousAt.comp (huc.continuousAt hK)).add
      (hec.continuousAt.comp (hgc.continuousAt hK))
    have h3 := L.isFold.half_lt_apply (s := 1) (by norm_num)
    obtain ⟨z, ⟨hz, hzK⟩, hzV⟩ := mem_closure_iff_nhds.1 hx _ (inter_mem
      (h2.eventually (lt_mem_nhds (show 0 < L.fold (u x) + L.height (g x) by
        rw [hux]; linarith))) hK)
    have hz0 : 0 ≤ L.fold (r z - L.height (g z)) + L.height (g z) := le_of_lt hz
    exact L.compl_side.ge ⟨g z, r z, Ioo_subset_Icc_self (L.mem_Ioo_of_nonneg hz0), hz0,
      hflow z hzK⟩ hzV
  refine ⟨c, ?_, fun x hx => ?_, fun x t ht => ?_⟩
  · set D := closure L.side.carrier ∩ {x | 0 ≤ a x}
    have hDc : IsClosed D := isClosed_closure.inter
      (isClosed_le continuous_const ha.isSplitting.cut.contMDiff.continuous)
    have hD8 : IsClosed (D ∩ {x | L.time x ≤ 8}) := hDc.inter (isClosed_le htc continuous_const)
    have hDK : D ∩ {x | L.time x ≤ 8} ⊆ K := fun x hx =>
      ha.mem_crossed hx.1.2 (hx.2.trans (by norm_num))
    have hu8 := huc.mono hDK
    have hlow : ContinuousOn c (D ∩ {x | L.time x ≤ 8} ∩ u ⁻¹' Iic 1) :=
      ((h.continuous.comp_continuousOn ((hθ.comp_continuousOn hu8).prodMk (hgc.mono hDK))).mono
        inter_subset_left).congr fun x hx => if_pos ⟨hx.1.2, hx.2⟩
    have hhigh : ContinuousOn c
        (D ∩ {x | L.time x ≤ 8} ∩ u ⁻¹' Ici 1 ∪ D ∩ {x | 8 ≤ L.time x}) := by
      refine (continuousOn_const (c := L.centre)).congr fun x hx => ?_
      rcases hx with ⟨hx, hux⟩ | ⟨hx, hx8⟩
      · rcases (show 1 ≤ u x from hux).eq_or_lt with h2 | h2
        · refine (if_pos ⟨hx.2, h2.ge⟩).trans ?_
          rw [← h2, hθ1, h1 _ (hedge x hx.1.1 (hDK hx) h2.symm)]
        · exact hc1 x h2
      · refine if_neg fun ⟨h2, h3⟩ => ?_
        have h4 : L.time x = 8 := le_antisymm h2 hx8
        have h5 := hr x (by rw [h4]; norm_num)
        have h6 := (L.isLensHeight.mem_Icc (g x)).2
        linarith [show r x - L.height (g x) ≤ 1 from h3]
    refine (hlow.union_of_isClosed hhigh (hu8.preimage_isClosed_of_isClosed hD8 isClosed_Iic)
      ((hu8.preimage_isClosed_of_isClosed hD8 isClosed_Ici).union
        (hDc.inter (isClosed_le continuous_const htc)))).mono fun x hx => ?_
    rcases le_total (L.time x) 8 with h2 | h2
    · rcases le_total (u x) 1 with h3 | h3
      · exact Or.inl ⟨⟨hx, h2⟩, h3⟩
      · exact Or.inr (Or.inl ⟨⟨hx, h2⟩, h3⟩)
    · exact Or.inr (Or.inr ⟨hx, h2⟩)
  · have h2 : L.time x ≤ 0 := by
      by_cases hxw : x = X.basepoint
      · rw [hxw, ← R.incl_point V, L.time_incl]
      · exact (ha.time_neg x hx.le hxw).le
    have hK : x ∈ K := ha.mem_crossed hx.ge (by linarith)
    refine ⟨-r x, ?_⟩
    rw [hc0 x (by linarith) ?_, hg x hK]
    have h3 : r x ≤ 0 := by
      by_contra! h3
      have := hs.cut.pos_of_lt hΦ (apply_crossTime hK).ge (neg_lt_zero.2 h3)
      rw [hΦ.map_zero] at this
      exact this.not_ge h2
    show r x - _ ≤ _
    rcases le_or_gt (-4) (r x) with h5 | h5
    · have := ha.le_height (g x) (r x) ⟨h5, by linarith⟩ (by rw [hflow x hK, hx])
      linarith
    · linarith [(L.isLensHeight.mem_Icc (g x)).1]
  · have ht' : t ∈ Icc (-16 : ℝ) 16 := Icc_subset_Icc (by norm_num) (by norm_num) ht
    have h2 := L.time_flow ht' x
    have h3 := hr (L.flow t (R.incl V x)) (h2.symm ▸ ht')
    have h4 : g (L.flow t (R.incl V x)) = x := (R.isSmoothEmbedding V).isEmbedding.injective (by
      rw [hg _ ⟨_, L.isCollared.apply_foot _ (h2.symm ▸ ht')⟩, h3, h2, hΦ.neg_apply])
    have h5 : u (L.flow t (R.incl V x)) = t - L.height x := by simp only [u, h3, h2, h4]
    refine ⟨fun h6 => ?_, fun h6 => hc1 _ (by rw [h5]; linarith), fun h6 => ?_⟩
    · rw [hc0 _ (by rw [h2]; linarith [ht.2]) (by rw [h5]; linarith), h4]
    · show L.height (if _ then _ else _) ≤ _
      split_ifs
      · exact hh _ _ (h4.symm ▸ h6)
      · linarith [L.isLensHeight.apply_lt]

variable (L)

/-- **Collapse and projection** of the boundary of the complement of a lens. -/
theorem exists_collapse (ha : L.IsCore a) :
    ∃ (p q : C(R.surface L.side, R.surface V)) (c : X.carrier → R.surface V),
      (∀ y, ∃ t ∈ Icc (-4 : ℝ) 4, R.incl L.side y = L.flow t (R.incl V (q y))) ∧
      (∀ y, -1 / 2 ≤ L.height (q y) → R.incl L.side y = R.incl V (q y) → p y = q y) ∧
      (∀ y, -1 / 2 ≤ L.height (q y) → R.incl L.side y ≠ R.incl V (q y) → p y = L.centre) ∧
      (∀ y, L.height (q y) ≤ -1 / 2 → L.height (p y) ≤ -1 / 2) ∧
      ContinuousOn c (closure L.side.carrier ∩ {x | 0 ≤ a x}) ∧
      (∀ x, a x = 0 → ∃ t, L.flow t x = R.incl V (c x)) ∧ (∀ x, p x = c (R.incl L.side x)) ∧
      ∃ H : ℝ → R.surface L.side → X.carrier, Continuous (uncurry H) ∧
        (∀ x, H 0 x = R.incl L.side x) ∧ (∀ x, H 1 x = R.incl V (q x)) ∧ (∀ s x, 0 ≤ a (H s x)) ∧
          ∀ s, H s (R.surface L.side).point = X.basepoint := by
  have hΦ := L.isCollared.isFlowOf
  have hIcc : Icc (-4 : ℝ) 4 ⊆ Icc (-16) 16 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hi := (R.incl L.side).continuous
  obtain ⟨c, hc, hca, hct⟩ := ha.exists_collapseMap
  choose q t ht h0 hq using fun y => L.range_incl_side.le (mem_range_self y)
  have htime : ∀ y, L.time (R.incl L.side y) = t y := fun y => by
    rw [← hq, L.time_flow (hIcc (ht y))]
  have htc : Continuous t := (L.contMDiff_time.continuous.comp hi).congr htime
  have hqc : Continuous q := (L.continuousOn_foot.comp_continuous hi fun y =>
    show L.time _ ∈ _ from htime y ▸ hIcc (ht y)).congr fun y => by
      rw [comp_apply, ← hq, L.foot_flow (hIcc (ht y))]
  -- the orbits from the boundary to the surface are above the core
  let σ : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have haH : ∀ s y, 0 ≤ a (L.flow ((1 - σ s) * t y) (R.incl V (q y))) := fun s y => by
    by_contra! hlt
    have ht' : (1 - σ s) * t y ∈ Icc (-4 : ℝ) 4 := by
      constructor <;> nlinarith [(ht y).1, (ht y).2, (hσ s).1, (hσ s).2]
    have h2 := ha.time_neg _ hlt.le fun h => (h ▸ hlt).ne ha.apply_basepoint
    rw [L.time_flow (hIcc ht')] at h2
    have h3 := ha.le_height _ _ ht' hlt.le
    have h4 : t y < 0 := by nlinarith [(hσ s).2]
    have h5 := h0 y
    rw [L.isFold.apply_of_le _ (by nlinarith [(hσ s).1])] at h5
    linarith
  have hH0 : ∀ y, L.flow ((1 - σ 0) * t y) (R.incl V (q y)) = R.incl L.side y := fun y => by
    simp [σ, hq]
  have hD : ∀ y, R.incl L.side y ∈ closure L.side.carrier ∩ {x | 0 ≤ a x} := fun y =>
    ⟨frontier_subset_closure ((R.range_incl L.side).le (mem_range_self y)), hH0 y ▸ haH 0 y⟩
  refine ⟨⟨fun y => c (R.incl L.side y), hc.comp_continuous hi hD⟩, ⟨q, hqc⟩, c,
    fun y => ⟨t y, ht y, (hq y).symm⟩,
    fun y (hy : _ ≤ L.height (q y)) (hyq : _ = R.incl V (q y)) => ?_,
    fun y (hy : _ ≤ L.height (q y)) (hyq : _ ≠ R.incl V (q y)) => ?_,
    fun y hy => ?_, hc, hca, fun _ => rfl,
    fun s y => L.flow ((1 - σ s) * t y) (R.incl V (q y)), ?_, hH0, fun y => ?_, haH, fun s => ?_⟩
  · have h2 : t y = 0 := by rw [← htime, hyq, L.time_incl]
    have h3 := (hct (q y) (t y) (ht y)).1 (by linarith)
    rwa [hq] at h3
  · have h2 := (hct (q y) (t y) (ht y)).2.1 ?_
    · rwa [hq] at h2
    by_contra! h3
    have h4 : t y - L.height (q y) ≤ 1 / 2 := not_lt.1 fun h4 => by
      linarith [L.isFold.half_lt_apply ⟨h4, by linarith⟩, h0 y]
    have h5 := h0 y
    rw [L.isFold.apply_of_le _ h4, sub_add_cancel] at h5
    exact hyq (by rw [← hq, h5, hΦ.map_zero])
  · have h2 := (hct (q y) (t y) (ht y)).2.2 hy
    rwa [hq] at h2
  · exact hΦ.continuous.comp (((continuous_const.sub (continuous_const.max
      (continuous_const.min continuous_fst))).mul (htc.comp continuous_snd)).prodMk
        ((R.incl V).continuous.comp (hqc.comp continuous_snd)))
  · simp [σ, hΦ.map_zero]
  · have h2 : t (R.surface L.side).point = 0 := by
      rw [← htime, R.incl_point, ← R.incl_point V, L.time_incl]
    have h3 := hq (R.surface L.side).point
    rw [h2, R.incl_point] at h3
    simpa [h2] using h3

end SideReading.Lens

end FurtherProofs.FloerNaturality

end
