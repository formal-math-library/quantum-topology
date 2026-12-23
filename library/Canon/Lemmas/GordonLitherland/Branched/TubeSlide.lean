/-
The slide of the radial tube onto the pushed surface and its lift to the branched cover.
-/
import Canon.Lemmas.GordonLitherland.Branched.Frame
import Canon.Lemmas.Knot.GordonLitherland.NormalAlong

/-!
# Sliding the tube onto the pushed surface

Over the tube a point moves straight to its foot on the surface while its radius moves linearly
to the depth of the foot.  The cut ball stays in the cone domain, the cut in the cut, and the
points of the side region keep their direction, so the slide lifts to the cover: sheet by sheet
over the cut ball, by the odd direction over the cut.

## Main definitions

* `Knot.GordonLitherland.BranchFrame.slidePoint`: the slide in the ball.

## Main results

* `Knot.GordonLitherland.BranchFrame.exists_tubeSlide`: the lift, a homotopy from the inclusion
  of the part of the cover over the tube to a map through the pushed surface which keeps each
  sheet.
-/

open scoped Topology InnerProductSpace unitInterval
open Set Metric Filter

noncomputable section

namespace Knot.GordonLitherland.BranchFrame

variable {M : Type} [TopologicalSpace M] {F C : Set E3} {f : E3 → ℝ} {π : M → E4}
  (D : BranchFrame F C f π)

/-- The radius at time `t` of the slide of `y`. -/
def slideRadius (t : ℝ) (y : E4) : ℝ := (1 - t) * ‖y‖ + t * (1 - f (D.p (radialPoint y)))

/-- The point of space under the slide of `y` at time `t`. -/
def slideBase (t : ℝ) (y : E4) : E3 :=
  AffineMap.lineMap (radialPoint y) (D.p (radialPoint y)) t

/-- The slide of `y` at time `t` towards the pushed surface. -/
def slidePoint (t : ℝ) (y : E4) : E4 := D.slideRadius t y • (stereoInv (D.slideBase t y) : E4)

variable {c : ℝ} {t : ℝ} {y : E4}

/-- A point of the tube lies on the ray of its radial point. -/
theorem eq_of_mem_tube (hy : y ∈ D.tube c) : y = ‖y‖ • (stereoInv (radialPoint y) : E4) :=
  eq_smul_stereoInv_radialPoint hy.1 hy.2.1

/-- The foot of a point of the tube is in the surface. -/
theorem foot_mem (hy : y ∈ D.tube c) : D.p (radialPoint y) ∈ F := D.retraction.mem _ hy.2.2.1

/-- The radius of the slide is positive. -/
theorem slideRadius_pos (hy : y ∈ D.tube c) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < D.slideRadius t y := by
  have h1 := (D.depth.mem_Ico (D.foot_mem hy)).2
  rcases ht.1.eq_or_lt with rfl | ht0
  · simpa [slideRadius] using hy.1
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) (norm_nonneg _))
      (mul_pos ht0 (sub_pos.2 h1))

/-- The radius of the slide is at most one. -/
theorem slideRadius_le_one (hy : y ∈ D.tube c) (hyB : y ∈ closedBall (0 : E4) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : D.slideRadius t y ≤ 1 := by
  have h1 := (D.depth.mem_Ico (D.foot_mem hy)).1
  rw [mem_closedBall_zero_iff] at hyB
  rw [slideRadius]
  nlinarith [mul_le_mul_of_nonneg_left hyB (sub_nonneg.2 ht.2), mul_nonneg ht.1 h1]

/-- The norm of the slide is its radius. -/
theorem norm_slidePoint (hy : y ∈ D.tube c) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖D.slidePoint t y‖ = D.slideRadius t y :=
  norm_smul_stereoInv (D.slideRadius_pos hy ht).le _

/-- The radial point of the slide is its base. -/
theorem radialPoint_slidePoint (hy : y ∈ D.tube c) (ht : t ∈ Icc (0 : ℝ) 1) :
    radialPoint (D.slidePoint t y) = D.slideBase t y :=
  radialPoint_smul (D.slideRadius_pos hy ht) _

/-- The slide starts at the point. -/
theorem slidePoint_zero (hy : y ∈ D.tube c) : D.slidePoint 0 y = y := by
  simp only [slidePoint, slideRadius, slideBase, AffineMap.lineMap_apply_zero, sub_zero, one_mul,
    zero_mul, add_zero]
  exact (D.eq_of_mem_tube hy).symm

/-- The slide ends on the pushed surface, at the foot. -/
theorem slidePoint_one : D.slidePoint 1 y =
    (1 - f (D.p (radialPoint y))) • (stereoInv (D.p (radialPoint y)) : E4) := by
  simp [slidePoint, slideRadius, slideBase]

/-- The slide is continuous on the tube. -/
theorem continuousOn_slidePoint :
    ContinuousOn (fun a : ℝ × E4 => D.slidePoint a.1 a.2) (univ ×ˢ D.tube c) := by
  obtain ⟨-, hrc⟩ := continuousOn_radialPoint
  have hr : ContinuousOn (fun a : ℝ × E4 => radialPoint a.2) (univ ×ˢ D.tube c) :=
    hrc.comp continuous_snd.continuousOn fun a ha => ⟨ha.2.1, ha.2.2.1⟩
  have hq : ContinuousOn (fun a : ℝ × E4 => D.p (radialPoint a.2)) (univ ×ˢ D.tube c) :=
    D.retraction.continuousOn.comp hr fun a ha => ha.2.2.2.1
  have hs : Continuous fun x : E3 => (stereoInv x : E4) :=
    continuous_subtype_val.comp continuous_stereoInv
  refine ContinuousOn.smul
    (f := fun a : ℝ × E4 => D.slideRadius a.1 a.2)
    (g := fun a : ℝ × E4 => (stereoInv (D.slideBase a.1 a.2) : E4)) ?_
    (hs.comp_continuousOn (f := fun a : ℝ × E4 => D.slideBase a.1 a.2) ?_)
  · exact ((continuousOn_const.sub continuous_fst.continuousOn).mul
      (continuous_norm.comp continuous_snd).continuousOn).add
      (continuous_fst.continuousOn.mul
        (continuousOn_const.sub (D.depth.continuous.comp_continuousOn hq)))
  · simp only [slideBase, AffineMap.lineMap_apply_module]
    exact ((continuousOn_const.sub continuous_fst.continuousOn).smul hr).add
      (continuous_fst.continuousOn.smul hq)

/-- The slide of a point of the pushed surface is constant. -/
theorem slidePoint_of_mem_branchSet (hy : y ∈ branchSet F f) :
    D.slidePoint t y = y := by
  obtain ⟨x, hx, rfl⟩ := hy
  have h0 : 0 < 1 - f x := sub_pos.2 (D.depth.mem_Ico hx).2
  simp only [slidePoint, slideRadius, slideBase, radialPoint_smul h0, D.retraction.apply_self hx,
    norm_smul_stereoInv h0.le, AffineMap.lineMap_same_apply]
  ring_nf

/-- The slide keeps the cone domain. -/
theorem slidePoint_mem_coneDomain (hy : y ∈ D.tube c) (hyU : y ∈ coneDomain F f)
    (ht : t ∈ Icc (0 : ℝ) 1) : D.slidePoint t y ∈ coneDomain F f := by
  rcases hyU with hyU | hyU
  swap
  · rw [D.slidePoint_of_mem_branchSet hyU]
    exact Or.inr hyU
  rcases ht.2.eq_or_lt with rfl | ht1
  · rw [slidePoint_one]
    exact push_mem_coneDomain (D.foot_mem hy)
  refine Or.inl ⟨mem_closedBall_zero_iff.2
    ((D.norm_slidePoint hy ht).le.trans (D.slideRadius_le_one hy hyU.1 ht)), fun hc => ?_⟩
  rw [slidePoint, D.depth.smul_mem_cutSet_iff (D.slideRadius_pos hy ht)] at hc
  obtain ⟨hF, h1, -⟩ := hc
  have hxF : radialPoint y ∈ F := by_contra fun hxF =>
    D.retraction.lineMap_notMem hy.2.2.1 hxF ⟨ht.1, ht1⟩ hF
  have hlt : ‖y‖ < 1 - f (radialPoint y) := by
    by_contra hge
    exact hyU.2 (D.depth.mem_cutSet_iff.2 ⟨_, hxF, not_lt.1 hge,
      mem_closedBall_zero_iff.1 hyU.1, D.eq_of_mem_tube hy⟩)
  rw [slideRadius, slideBase, D.retraction.apply_self hxF, AffineMap.lineMap_same_apply] at h1
  nlinarith [mul_lt_mul_of_pos_left hlt (sub_pos.2 ht1)]

/-- Before its end the slide keeps the side region, and the foot. -/
theorem slidePoint_mem_sideRegion (hy : y ∈ sideRegion F f D.δ D.p) (hyT : y ∈ D.tube c)
    (ht : t ∈ Ico (0 : ℝ) 1) : D.slidePoint t y ∈ sideRegion F f D.δ D.p ∧
      D.p (radialPoint (D.slidePoint t y)) = D.p (radialPoint y) := by
  obtain ⟨hth, h1, h2, -, -⟩ := radialPoint_of_mem_sideRegion hy
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  obtain ⟨hmem, hfoot⟩ := D.retraction.apply_lineMap hth ht'
  refine ⟨⟨D.slideBase t y, hmem, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [D.norm_slidePoint hyT ht', slideBase, hfoot, slideRadius]
    nlinarith [mul_lt_mul_of_pos_left h1 (sub_pos.2 ht.2)]
  · rw [D.norm_slidePoint hyT ht']
    exact D.slideRadius_le_one hyT (mem_closedBall_zero_iff.2 h2) ht'
  · rw [D.norm_slidePoint hyT ht']
    exact D.slideRadius_pos hyT ht'
  · rw [D.norm_slidePoint hyT ht']
    rfl
  · rw [D.radialPoint_slidePoint hyT ht', slideBase, hfoot]

/-- Before its end the slide of a point beside the cut has the same direction from the foot. -/
theorem unitDisplacement_slidePoint (hy : y ∈ sideRegion F f D.δ D.p) (hyT : y ∈ D.tube c)
    (ht : t ∈ Ico (0 : ℝ) 1) :
    unitDisplacement D.p (D.slidePoint t y) = unitDisplacement D.p y := by
  obtain ⟨-, hp⟩ := D.slidePoint_mem_sideRegion hy hyT ht
  have he : D.slideBase t y - D.p (radialPoint y) =
      (1 - t) • (radialPoint y - D.p (radialPoint y)) := by
    rw [slideBase, AffineMap.lineMap_apply_module]
    module
  rw [unitDisplacement, hp, D.radialPoint_slidePoint hyT ⟨ht.1, ht.2.le⟩, he, unitDisplacement,
    norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2.le), smul_smul]
  congr 1
  field_simp [(sub_pos.2 ht.2).ne']

/-- A point under the slide of `q` over which the direction of `q` is kept. -/
def IsSlideLift (t : ℝ) (q q' : M) : Prop :=
  π q' = D.slidePoint t (π q) ∧
    (∀ i, π q ∈ cutBall F f → q = D.s i (π q) → q' = D.s i (D.slidePoint t (π q))) ∧
    (π q ∈ sideRegion F f D.δ D.p → t < 1 → D.e q' = D.e q)

/-- Over the tube the lifts of the slide exist. -/
theorem exists_isSlideLift {q : M} (hq : π q ∈ D.tube c) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ q', D.IsSlideLift t q q' := by
  have hB := D.cover.mem_closedBall q
  by_cases hU : π q ∈ cutBall F f
  · obtain ⟨i, hi⟩ := D.sheets.exists_eq q hU
    have hm := D.slidePoint_mem_coneDomain hq (Or.inl hU) ht
    refine ⟨D.s i (D.slidePoint t (π q)), D.sheets.proj i _ hm, fun j _ hj => ?_, fun hs ht1 => ?_⟩
    · rw [D.sheets.index_eq hU (hi.symm.trans hj)]
    · obtain ⟨hs', -⟩ := D.slidePoint_mem_sideRegion hs hq ⟨ht.1, ht1⟩
      conv_rhs => rw [hi]
      rw [D.odd.eq_smul i _ ⟨hU, hs⟩, D.odd.eq_smul i _ ⟨hm.resolve_right
        (D.retraction.notMem_branchSet D.depth hs'), hs'⟩,
        D.unitDisplacement_slidePoint hs hq ⟨ht.1, ht1⟩]
  obtain ⟨a, ha⟩ := D.cover.exists_eq (mem_closedBall_zero_iff.2
    ((D.norm_slidePoint hq ht).le.trans (D.slideRadius_le_one hq hB ht)))
  by_cases hs : π q ∈ sideRegion F f D.δ D.p ∧ t < 1
  swap
  · exact ⟨a, ha, fun i h _ => absurd h hU, fun h1 h2 => absurd ⟨h1, h2⟩ hs⟩
  obtain ⟨hs', hp⟩ := D.slidePoint_mem_sideRegion hs.1 hq ⟨ht.1, hs.2⟩
  have hFC : D.p (radialPoint (π q)) ∈ F \ C :=
    ⟨D.foot_mem hq, D.depth.retraction_notMem_edge hs.1⟩
  have hsurf := D.isSurfaceAt _ hFC
  obtain ⟨U, n, -, hqU, -, -, hn⟩ :=
    exists_localNormal D.isSurfaceAt D.isSurfaceWithEdgeAt hFC.1
  obtain ⟨hn1, hset⟩ := hn _ ⟨hqU, hFC.1⟩
  obtain ⟨u, hu, hue⟩ := exists_eq_smul_normal hset fun w hw => D.odd.inner_eq q hs.1 w
    (mem_posTangentConeAt_of_mem_tangentConeAt hsurf hFC.1 hw)
  obtain ⟨v, hv, hve⟩ := exists_eq_smul_normal hset (v := D.e a) fun w hw =>
    D.odd.inner_eq a (ha ▸ hs') w (by
      rw [ha, hp]
      exact mem_posTangentConeAt_of_mem_tangentConeAt hsurf hFC.1 hw)
  rw [D.odd.norm_eq q hs.1] at hu
  rw [D.odd.norm_eq a (ha ▸ hs')] at hv
  rcases (abs_eq_abs.1 (hv.trans hu.symm)) with e | e
  · exact ⟨a, ha, fun i h _ => absurd h hU, fun _ _ => by rw [hve, hue, e]⟩
  · have hb : D.slidePoint t (π q) ∈ closedBall (0 : E4) 1 \ branchSet F f :=
      ⟨ha ▸ D.cover.mem_closedBall a, D.retraction.notMem_branchSet D.depth hs'⟩
    obtain ⟨a', b', hab, hall⟩ := Nat.card_eq_two_iff.1 (D.cover.natCard_fiber _ hb)
    obtain ⟨b, hba, hπb⟩ : ∃ b, b ≠ a ∧ π b = D.slidePoint t (π q) := by
      by_cases h : a'.1 = a
      · exact ⟨b'.1, fun h' => hab (Subtype.ext (h.trans h'.symm)), b'.2⟩
      · exact ⟨a'.1, h, a'.2⟩
    refine ⟨b, hπb, fun i h _ => absurd h hU, fun _ _ => ?_⟩
    rw [D.odd.eq_neg a b (ha ▸ hs') (hπb.trans ha.symm) hba, hve, hue, e, neg_smul, neg_neg]

/-- **The slide of the part of the cover over the tube.** -/
theorem exists_tubeSlide [T2Space M] [CompactSpace M] (c : ℝ) :
    ∃ (H : C(I × ↥(π ⁻¹' D.tube c), M)) (r : C(↥(π ⁻¹' D.tube c), F)),
      (∀ q, H (0, q) = q) ∧ (∀ q, H (1, q) = D.sheetMap 0 (D.pushMap (r q))) ∧
      ∀ i (q : ↥(π ⁻¹' D.tube c)), (q : M) ∈ D.sheetSet i →
        ∀ t, H (t, q) ∈ range (D.sheetMap i) := by
  classical
  set T : Set M := π ⁻¹' D.tube c
  choose g hg using fun a : I × T => D.exists_isSlideLift a.2.2 a.1.2
  have hπc : Continuous fun a : I × T => D.slidePoint a.1 (π a.2) :=
    D.continuousOn_slidePoint.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (D.cover.continuous.comp (continuous_subtype_val.comp continuous_snd)))
      fun a => ⟨trivial, a.2.2⟩
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun a₀ => ?_
    have hπg : Tendsto (π ∘ g) (𝓝 a₀) (𝓝 (π (g a₀))) := by
      rw [(hg a₀).1]
      exact (hπc.tendsto a₀).congr fun a => (hg a).1.symm
    by_cases hU : π a₀.2 ∈ cutBall F f
    · obtain ⟨i, hi⟩ := D.sheets.exists_eq _ hU
      have hev : ∀ᶠ a : I × T in 𝓝 a₀, (a.2 : M) ∈ D.sheetSet i :=
        (continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds
          ((D.isOpen_sheetSet i).mem_nhds ⟨hU, hi⟩)
      rw [ContinuousAt, (hg a₀).2.1 i hU hi]
      refine Tendsto.congr' (hev.mono fun a ha => ((hg a).2.1 i ha.1 ha.2).symm) ?_
      refine (D.sheets.continuousOn i _ ?_).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hπc.tendsto a₀, hev.mono fun a ha => ?_⟩)
      · exact D.slidePoint_mem_coneDomain a₀.2.2 (Or.inl hU) a₀.1.2
      · exact D.slidePoint_mem_coneDomain a.2.2 (Or.inl ha.1) a.1.2
    by_cases hb : π (g a₀) ∈ branchSet F f
    · exact D.cover.tendsto_lift_of_mem hb hπg
    have hcut : π a₀.2 ∈ cutSet F f \ branchSet F f := by
      refine ⟨by_contra fun hc => hU ⟨D.cover.mem_closedBall _, hc⟩, fun h => hb ?_⟩
      rw [(hg a₀).1, D.slidePoint_of_mem_branchSet h]
      exact h
    have hs₀ := D.retraction.cutSet_diff_subset D.depth hcut
    have ht₀ : (a₀.1 : ℝ) < 1 := a₀.1.2.2.lt_of_ne fun h1 => hb (by
      rw [(hg a₀).1, h1, slidePoint_one]
      exact mem_image_of_mem (fun x => (1 - f x) • (stereoInv x : E4)) (D.foot_mem a₀.2.2))
    have hs₀' := (D.slidePoint_mem_sideRegion hs₀ a₀.2.2 ⟨a₀.1.2.1, ht₀⟩).1
    obtain ⟨O, hO, hOeq⟩ := D.retraction.exists_isOpen_sideRegion D.depth
    have hside : ∀ᶠ a : I × T in 𝓝 a₀, π a.2 ∈ sideRegion F f D.δ D.p ∧ (a.1 : ℝ) < 1 := by
      refine Filter.Eventually.and ?_
        ((continuous_subtype_val.comp continuous_fst).continuousAt.eventually_lt_const ht₀)
      rw [hOeq] at hs₀ ⊢
      filter_upwards [(D.cover.continuous.comp (continuous_subtype_val.comp
        continuous_snd)).continuousAt.preimage_mem_nhds (hO.mem_nhds hs₀.1)] with a ha
      exact ⟨ha, D.cover.mem_closedBall _⟩
    refine D.odd.tendsto_lift D.cover ((hg a₀).1 ▸ hs₀') hπg (hside.mono fun a ha => ?_) ?_
    · show π (g a) ∈ _
      rw [(hg a).1]
      exact (D.slidePoint_mem_sideRegion ha.1 a.2.2 ⟨a.1.2.1, ha.2⟩).1
    · rw [(hg a₀).2.2 hs₀ ht₀]
      refine Tendsto.congr' (hside.mono fun a ha => ((hg a).2.2 ha.1 ha.2).symm) ?_
      exact (D.odd.continuousOn (a₀.2 : M) hs₀).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(continuous_subtype_val.comp continuous_snd).tendsto a₀, hside.mono fun a ha => ha.1⟩)
  have hr : Continuous fun q : T => D.p (radialPoint (π q)) :=
    D.retraction.continuousOn.comp_continuous
      (continuousOn_radialPoint.2.comp_continuous (D.cover.continuous.comp continuous_subtype_val)
        fun q => ⟨q.2.1, q.2.2.1⟩) fun q => q.2.2.2.1
  refine ⟨⟨g, hgc⟩, ⟨fun q => ⟨_, D.foot_mem q.2⟩, hr.subtype_mk _⟩, fun q => ?_, fun q => ?_,
    fun i q hq t => ?_⟩
  · show g (0, q) = q
    obtain ⟨hp, hsheet, he⟩ := hg (0, q)
    simp only [Set.Icc.coe_zero, D.slidePoint_zero q.2] at hp hsheet he
    by_cases hb : π q ∈ branchSet F f
    · exact D.cover.eq_of_mem _ _ hb hp
    by_cases hU : π q ∈ cutBall F f
    · obtain ⟨i, hi⟩ := D.sheets.exists_eq q hU
      exact (hsheet i hU hi).trans hi.symm
    have hs := D.retraction.cutSet_diff_subset D.depth
      ⟨by_contra fun hc => hU ⟨D.cover.mem_closedBall _, hc⟩, hb⟩
    by_contra hne
    have h2 := D.odd.eq_neg q _ hs hp hne
    rw [he hs zero_lt_one, ← sub_eq_zero, sub_neg_eq_add, ← two_smul ℝ, smul_eq_zero] at h2
    simpa [h2.resolve_left two_ne_zero] using D.odd.norm_eq q hs
  · show g (1, q) = _
    have hmem : π (D.sheetMap 0 (D.pushMap ⟨_, D.foot_mem q.2⟩)) =
        (1 - f (D.p (radialPoint (π q)))) • (stereoInv (D.p (radialPoint (π q))) : E4) :=
      D.sheets.proj 0 _ (D.pushMap ⟨_, D.foot_mem q.2⟩).2
    refine D.cover.eq_of_mem _ _ ?_ ?_
    · show π (D.sheetMap 0 (D.pushMap ⟨_, D.foot_mem q.2⟩)) ∈ _
      rw [hmem]
      exact mem_image_of_mem (fun x => (1 - f x) • (stereoInv x : E4)) (D.foot_mem q.2)
    · rw [(hg (1, q)).1, Set.Icc.coe_one, slidePoint_one]
      exact hmem.symm
  · exact ⟨⟨_, D.slidePoint_mem_coneDomain q.2 (Or.inl hq.1) t.2⟩,
      ((hg (t, q)).2.1 i hq.1 hq.2).symm⟩

end Knot.GordonLitherland.BranchFrame
