import Canon.Lemmas.Links2.Proofs.StatedTangle.Components
import Canon.Lemmas.Links2.Proofs.StatedTangle.VerticalFraming
import Canon.Lemmas.Skein.HalfDiscSide
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.ParallelArc
import Canon.Published2.SurfaceTangle.Subtangle
import Canon.Published3.Manifold3.BoundaryParallelArc

/-!
# Arcs of a tangle parallel to the boundary

In the proofs on skein algebras of marked surfaces an arc of a vertically framed tangle is parallel
to the boundary along a closed disc: the upper half of the unit circle goes to the shadow of the arc
and the lower half to the boundary, and no other part of the tangle lies over the disc.  Officially
the shadow of the arc is a boundary-parallel arc in the complement of the shadows of the other
components.  The disc of the proofs may contain marked points on the boundary of the surface; the
official one lies in the surface without its marked points.  When the disc contains no marked point,
the two notions agree.

## Main results

* `Published2.Links.SurfaceTangle.isBoundaryParallelArc_ofCurves_iff`
-/

open Set Canon.Skein Skein Published2.SurfaceTangle Published2.Links.StatedTangle
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SurfaceTangle

/-- The unit circle in coordinates. -/
theorem norm_eq_one_iff {z : ℂ} : ‖z‖ = 1 ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero, Complex.sq_norm, Complex.normSq_apply,
    sq, sq]

variable {S : Canon.MarkedSurface} {α : Tangle S.punctured} {r : ℝ} {L : Type*}

/-- The vertical band over a component of a tangle. -/
abbrev bandOver (α : Tangle S.punctured) (r : ℝ) :
    Fin α.numLoops ⊕ Fin α.numArcs → Set (S.punctured × ℝ) :=
  Sum.elim (band (verticalFraming (loopPoint α) r))
    fun j => verticalFraming (arcPoint α) r j '' bandRect

/-- A point of a vertical band lies over a point of the component. -/
theorem exists_core {k : Fin α.numLoops ⊕ Fin α.numArcs} {x : S.punctured × ℝ}
    (hx : x ∈ bandOver α r k) : ∃ y ∈ α.componentImage k, y.1 = x.1 := by
  rcases k with i | j
  · obtain ⟨p, -, rfl⟩ := hx
    exact ⟨_, ⟨p.1, rfl⟩, rfl⟩
  · obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨_, ⟨p.1, hp.1, rfl⟩, rfl⟩

/-- The points of a component lie in its vertical band. -/
theorem mem_bandOver {k : Fin α.numLoops ⊕ Fin α.numArcs} {x : S.punctured × ℝ}
    (hx : x ∈ α.componentImage k) : x ∈ bandOver α r k := by
  rcases k with i | j
  · obtain ⟨t, rfl⟩ := hx
    exact ⟨(t, 0), by simp, verticalFraming_zero (loopPoint α) r i t⟩
  · obtain ⟨t, ht, rfl⟩ := hx
    exact ⟨(t, 0), ⟨ht, by simp⟩, verticalFraming_zero (arcPoint α) r j t⟩

/-- The points of the vertical bands over a tangle. -/
theorem mem_ofCurves_iff (h : IsPresentation (𝓡∂ 2) (verticalFraming (loopPoint α) r)
    (verticalFraming (arcPoint α) r)) (σ : Fin α.numArcs → Bool → L) (x : S.punctured × ℝ) :
    x ∈ (ofCurves h σ).1.1 ↔ ∃ k, x ∈ bandOver α r k := by
  change x ∈ bandSystemSet _ _ ↔ _
  rw [bandSystemSet, bandSet_eq_iUnion, Sum.exists]
  simp [bandOver, arcBandSet]

/-- The vertical bands over different components are disjoint. -/
theorem bandOver_unique (h : IsPresentation (𝓡∂ 2) (verticalFraming (loopPoint α) r)
    (verticalFraming (arcPoint α) r)) {k l : Fin α.numLoops ⊕ Fin α.numArcs} {x : S.punctured × ℝ}
    (hk : x ∈ bandOver α r k) (hl : x ∈ bandOver α r l) : k = l := by
  obtain ⟨e, he⟩ := exists_bandEquiv h (B := bandSystemSet _ _) rfl
  have hx := (mem_ofCurves_iff h (fun _ _ => ()) x).2 ⟨k, hk⟩
  exact e.injective ((he k ⟨x, hx⟩ hk).trans (he l ⟨x, hx⟩ hl).symm)

/-- The points of a component of the vertical bands. -/
theorem mk_eq_mk_iff (h : IsPresentation (𝓡∂ 2) (verticalFraming (loopPoint α) r)
    (verticalFraming (arcPoint α) r)) (σ : Fin α.numArcs → Bool → L)
    {k : Fin α.numLoops ⊕ Fin α.numArcs} {p q : (ofCurves h σ).1.1} (hp : p.1 ∈ bandOver α r k) :
    ConnectedComponents.mk q = ConnectedComponents.mk p ↔ q.1 ∈ bandOver α r k := by
  obtain ⟨e, he⟩ := exists_bandEquiv h (B := (ofCurves h σ).1.1) rfl
  refine ⟨fun hq => ?_, fun hq => (he k q hq).symm.trans (he k p hp)⟩
  obtain ⟨l, hl⟩ := (mem_ofCurves_iff h σ _).1 q.2
  obtain rfl := e.injective ((he l q hl).trans (hq.trans (he k p hp).symm))
  exact hl

/-- A continuous function on the unit interval is injective when it is so near every point. -/
theorem injOn_of_locally {x : ℝ → ℝ} (hx : ContinuousOn x (Icc 0 1))
    (hloc : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ ε > 0, InjOn x (Icc 0 1 ∩ Icc (u - ε) (u + ε))) :
    InjOn x (Icc 0 1) := by
  intro s hs t ht hst
  by_contra hne
  wlog hlt : s < t generalizing s t
  · exact this ht hs hst.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨c, hc, hextr⟩ := exists_isLocalExtr_Ioo hlt (hx.mono (Icc_subset_Icc hs.1 ht.2)) hst
  have hc0 : 0 < c := hs.1.trans_lt hc.1
  have hc1 : c < 1 := hc.2.trans_le ht.2
  obtain ⟨ε, hε, hinj⟩ := hloc c ⟨hc0, hc1⟩
  rw [Icc_inter_Icc] at hinj
  have ha : max 0 (c - ε) < c := max_lt hc0 (by linarith)
  have hb : c < min 1 (c + ε) := lt_min hc1 (by linarith)
  have hmem : ∀ᶠ y in nhds c, y ∈ Icc (max 0 (c - ε)) (min 1 (c + ε)) := Icc_mem_nhds ha hb
  have hcm : c ∈ Icc (max 0 (c - ε)) (min 1 (c + ε)) := ⟨ha.le, hb.le⟩
  have hmono := (hx.mono (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)))
    |>.strictMonoOn_of_injOn_Icc' (ha.trans hb).le hinj
  rcases hextr with hm | hm
  all_goals
    obtain ⟨y, hy, hy1, hy2⟩ := (hm.and hmem).exists_gt
    obtain ⟨z, hz, hz1, hz2⟩ := (hm.and hmem).exists_lt
    rcases hmono with hmono | hmono <;> linarith [hmono hcm hy2 hy, hmono hz2 hcm hz]

/-- A function along an arc with an embedded vertical band is injective when equal values only occur
over the same points of the surface. -/
theorem injOn_of_shadow (h : IsPresentation (𝓡∂ 2) (verticalFraming (loopPoint α) r)
    (verticalFraming (arcPoint α) r)) (hr : 0 < r) (i : Fin α.numArcs) {x : ℝ → ℝ}
    (hx : ContinuousOn x (Icc 0 1)) (hsh : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x s = x t →
      (arcPoint α i s).1 = (arcPoint α i t).1) : InjOn x (Icc 0 1) := by
  refine injOn_of_locally hx fun u hu => ?_
  have hc : ContinuousOn (fun t => (arcPoint α i t).2) (Icc 0 1) :=
    continuous_snd.comp_continuousOn (α.contMDiffOn_arcCurve i).continuousOn
  obtain ⟨ε, hε, hd⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (Icc_mem_nhds hu.1 hu.2)) r hr
  refine ⟨ε / 2, by positivity, fun s hs t ht hst => ?_⟩
  have hds : |(arcPoint α i s).2 - (arcPoint α i u).2| < r :=
    hd (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.2.1, hs.2.2])
  have hdt : |(arcPoint α i t).2 - (arcPoint α i u).2| < r :=
    hd (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2.1, ht.2.2])
  rw [abs_lt] at hds hdt
  set v := ((arcPoint α i t).2 - (arcPoint α i s).2) / (2 * r)
  have hv : |v| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * r), div_le_one (by positivity), abs_le]
    constructor <;> linarith
  have hv' : 2 * (r * v) = (arcPoint α i t).2 - (arcPoint α i s).2 := by
    simp only [v]
    field_simp
  have e := h.1.2.2.2.1 i i (s, v) ⟨hs.1, abs_le.1 hv⟩ (t, -v) ⟨ht.1, abs_le.1 (by rwa [abs_neg])⟩
    (Prod.ext (hsh s hs.1 t ht.1 hst) (by
      change (arcPoint α i s).2 + r * v = (arcPoint α i t).2 + r * -v
      linarith))
  exact congrArg Prod.fst e.2

/-- The points of the half disc of a parallel arc that lie on the boundary of the surface are those
of the lower half circle. -/
theorem mem_lower_of_mem_boundary {i : Fin α.numArcs} {f : Metric.closedBall (0 : ℂ) 1 → S.carrier}
    (hf : α.IsParallelArc i f) {z : Metric.closedBall (0 : ℂ) 1} (hz : f z ∈ S.boundary) :
    ‖z.1‖ = 1 ∧ z.1.im ≤ 0 := by
  have hz1 : ‖z.1‖ = 1 := by
    refine (mem_closedBall_zero_iff.1 z.2).eq_of_not_lt fun hlt => ?_
    let g : ℂ → S.carrier := Function.extend Subtype.val f fun _ => f z
    have hg : ∀ u : Metric.closedBall (0 : ℂ) 1, g u = f u :=
      Subtype.val_injective.extend_apply f _
    have hgc : ContinuousOn g (Metric.ball 0 1) := by
      refine ContinuousOn.mono ?_ Metric.ball_subset_closedBall
      rw [continuousOn_iff_continuous_domRestrict]
      exact hf.isEmbedding.continuous.congr fun u => (hg u).symm
    have hgi : InjOn g (Metric.ball 0 1) := fun u hu v hv e => by
      have e' := (hg ⟨u, Metric.ball_subset_closedBall hu⟩).symm.trans
        (e.trans (hg ⟨v, Metric.ball_subset_closedBall hv⟩))
      exact congrArg Subtype.val (hf.isEmbedding.injective e')
    have := (HalfDiscSide.isOpen_image_and_subset_interior Complex.finrank_real_complex
      Metric.isOpen_ball hgc hgi).2 ⟨z, by simpa using hlt, hg z⟩
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 this hz
  have hend : ∀ u : Metric.closedBall (0 : ℂ) 1, ‖u.1‖ = 1 → 0 ≤ u.1.im → f u ∈ S.boundary →
      ∃ b, ((α.arc i (endTime b)).proj.1 : S.carrier) = f u := fun u hu hu' hb => by
    obtain ⟨t, ht, e⟩ := hf.upper.superset ⟨u, ⟨hu, hu'⟩, rfl⟩
    obtain ⟨b, rfl⟩ := α.mem_endTimes_of_boundary i ht ((congrArg (· ∈ S.boundary) e).mpr hb)
    exact ⟨b, e⟩
  refine ⟨hz1, not_lt.1 fun him => ?_⟩
  obtain ⟨b, hb⟩ := hend z hz1 him.le hz
  obtain ⟨b₁, hb₁⟩ := hend ⟨1, by simp⟩ (by simp) (by simp) (hf.lower ⟨_, by simp, rfl⟩)
  obtain ⟨b₂, hb₂⟩ := hend ⟨-1, by simp⟩ (by simp) (by simp) (hf.lower ⟨_, by simp, rfl⟩)
  have h1 : b ≠ b₁ := by
    rintro rfl
    have := hf.isEmbedding.injective (hb.symm.trans hb₁)
    simp [this] at him
  have h2 : b ≠ b₂ := by
    rintro rfl
    have := hf.isEmbedding.injective (hb.symm.trans hb₂)
    simp [this] at him
  have h3 : b₁ ≠ b₂ := by
    rintro rfl
    have := congrArg Subtype.val (hf.isEmbedding.injective (hb₁.symm.trans hb₂))
    norm_num at this
  revert h1 h2 h3
  cases b <;> cases b₁ <;> cases b₂ <;> simp

/-- Complex conjugation of the closed unit disc. -/
def conjDisc : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
  Complex.conjLIE.toHomeomorph.subtype fun z => by simp

/-- Conjugation exchanges the upper and the lower half of the unit circle. -/
theorem conjDisc_mem_iff (z : Metric.closedBall (0 : ℂ) 1) :
    ‖(conjDisc z).1‖ = 1 ∧ (conjDisc z).1.im ≤ 0 ↔ ‖z.1‖ = 1 ∧ 0 ≤ z.1.im := by
  change ‖(starRingEnd ℂ) z.1‖ = 1 ∧ -z.1.im ≤ 0 ↔ _
  rw [RCLike.norm_conj, neg_nonpos]

/-- Conjugation exchanges the lower and the upper half of the unit circle. -/
theorem conjDisc_mem_iff' (z : Metric.closedBall (0 : ℂ) 1) :
    ‖(conjDisc z).1‖ = 1 ∧ 0 ≤ (conjDisc z).1.im ↔ ‖z.1‖ = 1 ∧ z.1.im ≤ 0 := by
  change ‖(starRingEnd ℂ) z.1‖ = 1 ∧ 0 ≤ -z.1.im ↔ _
  rw [RCLike.norm_conj, neg_nonneg]

/-- The shadow of a component of the official tangle is that of its arc. -/
theorem image_subtangle (h : IsPresentation (𝓡∂ 2) (verticalFraming (loopPoint α) r)
    (verticalFraming (arcPoint α) r)) (σ : Fin α.numArcs → Bool → L) (i : Fin α.numArcs)
    {p : (ofCurves h σ).1.1} (hp : p.1 ∈ arcPoint α i '' Icc 0 1) :
    Prod.fst '' ((ofCurves h σ).subtangle {ConnectedComponents.mk p}).1.1 =
      (fun t => (arcPoint α i t).1) '' Icc 0 1 := by
  have hpk : p.1 ∈ bandOver α r (.inr i) := mem_bandOver (k := .inr i) hp
  ext x
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, h1⟩ := exists_core ((mk_eq_mk_iff h σ hpk).1 hq)
    exact ⟨t, ht, h1⟩
  · rintro ⟨t, ht, rfl⟩
    have hx : arcPoint α i t ∈ bandOver α r (.inr i) := mem_bandOver (k := .inr i) ⟨t, ht, rfl⟩
    exact ⟨_, ⟨⟨_, (mem_ofCurves_iff h σ _).2 ⟨_, hx⟩⟩, (mk_eq_mk_iff h σ hpk).2 hx, rfl⟩, rfl⟩

/-- **Arcs parallel to the boundary.**  Let `α` be a vertically framed tangle of a marked surface,
and consider the official tangle of the vertical bands over the curves of `α`.  The shadow of its
component over the arc `i` is officially parallel to the boundary, in the complement of the shadows
of the other components, exactly when the arc `i` of `α` is so in the proofs, along a disc without
marked points. -/
theorem isBoundaryParallelArc_ofCurves_iff (hα : α.IsVertical) (hr : 0 < r)
    (h : IsPresentation (𝓡∂ 2) (verticalFraming (loopPoint α) r) (verticalFraming (arcPoint α) r))
    (σ : Fin α.numArcs → Bool → L) (i : Fin α.numArcs) {p : (ofCurves h σ).1.1}
    (hp : p.1 ∈ arcPoint α i '' Icc 0 1) :
    Published3.IsBoundaryParallelArc
        (Prod.fst '' ((ofCurves h σ).subtangle {ConnectedComponents.mk p}ᶜ).1.1)ᶜ
        ((𝓡∂ 2).boundary S.punctured) ∅
        (Prod.fst '' ((ofCurves h σ).subtangle {ConnectedComponents.mk p}).1.1) ↔
      ∃ f, α.IsParallelArc i f ∧ Disjoint (range f) S.marked := by
  have hpk : p.1 ∈ bandOver α r (.inr i) := mem_bandOver (k := .inr i) hp
  rw [image_subtangle h σ i hp]
  constructor
  · rintro ⟨D, hD, hR, hb, -, ha⟩
    have hup : ∀ t ∈ Icc (0 : ℝ) 1, ∃ w, (‖w.1‖ = 1 ∧ w.1.im ≤ 0) ∧ D w = (arcPoint α i t).1 :=
      fun t ht => ha.superset ⟨t, ht, rfl⟩
    refine ⟨fun z => (D (conjDisc z)).1, ⟨?_, ?_, ?_, ?_, ?_, hα.arc i, ?_⟩, ?_⟩
    · exact Topology.IsEmbedding.subtypeVal.comp (hD.comp conjDisc.isEmbedding)
    · ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨w, hw, e⟩ := hup t ht
        obtain ⟨z, rfl⟩ := conjDisc.surjective w
        exact ⟨z, (conjDisc_mem_iff z).1 hw, congrArg Subtype.val e⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨t, ht, e⟩ := ha.subset ⟨conjDisc z, (conjDisc_mem_iff z).2 hz, rfl⟩
        exact ⟨t, ht, congrArg Subtype.val e⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact (hb _).2 ((conjDisc_mem_iff' z).2 hz)
    · rintro _ hx ⟨z, rfl⟩
      exact absurd hx (D (conjDisc z)).2
    · choose w hw hfw using hup
      have hc : Continuous fun t : Icc (0 : ℝ) 1 => w t t.2 := by
        refine hD.continuous_iff.2 ?_
        exact (continuous_fst.comp_continuousOn
          (α.contMDiffOn_arcCurve i).continuousOn).domRestrict.congr fun t => (hfw t t.2).symm
      have hx : ∀ t (ht : t ∈ Icc (0 : ℝ) 1),
          IccExtend zero_le_one (fun t : Icc (0 : ℝ) 1 => (w t t.2).1.re) t = (w t ht).1.re :=
        fun t ht => IccExtend_of_mem _ _ ht
      have hinj := injOn_of_shadow h hr i (x := IccExtend zero_le_one fun t => (w t t.2).1.re)
        ((Complex.continuous_re.comp (continuous_subtype_val.comp hc)).Icc_extend').continuousOn
        fun s hs t ht hst => by
          rw [hx s hs, hx t ht] at hst
          rw [← hfw s hs, ← hfw t ht]
          have h1 := norm_eq_one_iff.1 (hw s hs).1
          have h2 := norm_eq_one_iff.1 (hw t ht).1
          refine congrArg D (Subtype.ext (Complex.ext hst (neg_injective ?_)))
          exact (sq_eq_sq₀ (neg_nonneg.2 (hw s hs).2) (neg_nonneg.2 (hw t ht).2)).1
            (by rw [hst] at h1; linarith)
      intro s hs t ht hst
      refine hinj hs ht ?_
      rw [hx s hs, hx t ht]
      refine congrArg (fun w => w.1.re) (hD.injective ?_)
      exact (hfw s hs).trans ((Subtype.ext hst).trans (hfw t ht).symm)
    · rintro k hk ⟨z, hz⟩
      obtain ⟨l, hl⟩ := Tangle.mem_image_iff_componentImage.1 hk
      have hk' : k ∈ (ofCurves h σ).1.1 := (mem_ofCurves_iff h σ _).2 ⟨l, mem_bandOver hl⟩
      have hl' : ConnectedComponents.mk ⟨k, hk'⟩ = ConnectedComponents.mk p := by
        by_contra hne
        exact hR ⟨_, Subtype.ext hz⟩ ⟨k, ⟨⟨k, hk'⟩, hne, rfl⟩, rfl⟩
      obtain rfl := bandOver_unique h (mem_bandOver hl) ((mk_eq_mk_iff h σ hpk).1 hl')
      exact hl
    · exact disjoint_left.2 (by rintro _ ⟨z, rfl⟩; exact (D (conjDisc z)).2)
  · rintro ⟨f, hf, hd⟩
    have hm : ∀ w, f (conjDisc w) ∈ S.punctured := fun w => disjoint_left.1 hd (mem_range_self _)
    refine ⟨fun w => ⟨f (conjDisc w), hm w⟩, ?_, ?_, fun w => ⟨fun hw => ?_, fun hw => ?_⟩,
      disjoint_empty _, ?_⟩
    · exact (hf.isEmbedding.comp conjDisc.isEmbedding).codRestrict _ hm
    · rintro _ ⟨w, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, hqw⟩
      obtain ⟨l, hl⟩ := (mem_ofCurves_iff h σ q).1 q.2
      obtain ⟨y, hy, hyq⟩ := exists_core hl
      obtain rfl := α.componentImage_unique (k := l) (l := .inr i) hy
        (hf.only y (Tangle.mem_image_iff_componentImage.2 ⟨l, hy⟩)
          ⟨_, (congrArg Subtype.val (hyq.trans hqw)).symm⟩)
      exact hq ((mk_eq_mk_iff h σ hpk).2 hl)
    · exact (conjDisc_mem_iff w).1 (mem_lower_of_mem_boundary hf hw)
    · exact hf.lower ⟨_, (conjDisc_mem_iff w).2 hw, rfl⟩
    · ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨t, ht, e⟩ := hf.upper.superset ⟨_, (conjDisc_mem_iff' w).2 hw, rfl⟩
        exact ⟨t, ht, Subtype.ext e⟩
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨z, hz, e⟩ := hf.upper.subset ⟨t, ht, rfl⟩
        obtain ⟨w, rfl⟩ := conjDisc.surjective z
        exact ⟨w, (conjDisc_mem_iff' w).1 hz, Subtype.ext e⟩

end Published2.Links.SurfaceTangle
