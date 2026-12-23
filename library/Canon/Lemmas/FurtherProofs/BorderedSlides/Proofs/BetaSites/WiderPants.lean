/-
Pants on the capped surface with a wider outer circle.
-/
import Canon.Lemmas.FloerAnalysis.Stab.ModelPoints
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.PantsStage
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.Wider

/-!
# Wider pants

Off the pants of a slide of a β-circle the capped surface is connected, since it is connected off
the β-circles and next to the outer circle of the pants.  So the pants can be made a little wider
at their outer circle.

## Main definitions

* `FurtherProofs.BorderedSlides.IsInner`: pants with a smaller outer circle.

## Main results

* `FurtherProofs.BorderedSlides.IsSlidePants.isPreconnected_compl_capped`: the complement.
* `FurtherProofs.BorderedSlides.IsSlidePants.isWider`: wider pants.
-/

open scoped Manifold ContDiff Topology
open Filter Set Metric BorderedFloer BorderedFloer.Gluing FloerAnalysis
open Manifold3 (circleSet)
open FloerAnalysis.HS (PantsShape roundCircle roundForm)
open FurtherProofs.BorderedGlue (mem_source_of_notMem_closure)
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

/-- **Connected next to it and off a thin set**, a space is connected off a closed set `K`: next to
the points of `K` off the thin set `B` there are only points of `K` and of the connected set `N`. -/
theorem isPreconnected_compl_of_collar {X : Type*} [TopologicalSpace X] {B K N : Set X}
    (hB : IsPreconnected Bᶜ) (hd : Dense Bᶜ) (hK : IsClosed K) (hN : IsPreconnected N)
    (hNK : Disjoint N K) (hnhds : ∀ x ∈ K, x ∉ B → K ∪ N ∈ 𝓝 x) : IsPreconnected Kᶜ := by
  classical
  refine isPreconnected_of_forall_constant fun f hf => ?_
  obtain ⟨V, hV⟩ : ∃ V, ∀ x ∈ N, f x = V := by
    rcases N.eq_empty_or_nonempty with rfl | ⟨x₀, h₀⟩
    · exact ⟨false, fun _ h => h.elim⟩
    · exact ⟨f x₀, fun x hx => hN.constant (hf.mono fun y hy => Set.disjoint_left.1 hNK hy) hx h₀⟩
  set g : X → Bool := fun x => if x ∈ K then V else f x
  have hg : ContinuousOn g Bᶜ := fun x hx => ContinuousAt.continuousWithinAt <| by
    by_cases hxK : x ∈ K
    · refine (continuousAt_const (y := V)).congr ?_
      filter_upwards [hnhds x hxK hx] with y hy
      by_cases hyK : y ∈ K
      · exact (if_pos hyK).symm
      · exact ((if_neg hyK).trans (hV y (hy.resolve_left hyK))).symm
    · refine (hf.continuousAt (hK.isOpen_compl.mem_nhds hxK)).congr ?_
      filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
      exact (if_neg hy).symm
  have key : ∀ x ∈ Kᶜ, ∃ y ∈ Bᶜ, g y = f x := fun x hx => by
    obtain ⟨y, ⟨hy, hyK⟩, hyB⟩ := mem_closure_iff_nhds.1 (hd x) _
      (inter_mem ((hf.continuousAt (hK.isOpen_compl.mem_nhds hx)).preimage_mem_nhds
        ((isOpen_discrete {f x}).mem_nhds rfl)) (hK.isOpen_compl.mem_nhds hx))
    exact ⟨y, hyB, (if_neg hyK).trans hy⟩
  intro x hx y hy
  obtain ⟨x', hx', ex⟩ := key x hx
  obtain ⟨y', hy', ey⟩ := key y hy
  exact ex.symm.trans ((hB.constant hg hx' hy').trans ey)

variable {k : ℕ} {Z : PointedMatchedCircle k} (C : AnalyticBorderedDiagram Z.reverse)
  {H : AnalyticBorderedDiagram Z} {i j : Fin H.genus} {p q : PantsShape} {ψ : ℂ → H.Surface}
  {O : Set ℂ}

/-- The upper circles of the capped surface are thin. -/
theorem dense_compl_upperCircle (H : AnalyticBorderedDiagram Z) :
    Dense (circleSet (upperCircle C H))ᶜ := by
  have hs := fun l => (upperCircle_spec C H).1 (upperIndex C H l)
  have h := dense_compl_iUnion_range (c := fun l => upperCircle C H (upperIndex C H l))
    ⟨fun l => (hs l).isEmbedding.injective,
      fun _ _ h => (upperCircle_spec C H).2 ((upperIndex C H).injective.ne h),
      fun l => ((hs l).comp_circleExp (by simp)).1.of_le (by simp),
      fun l s => DomainFiniteness.velocity_ne_zero (hs l) s⟩
  rwa [(upperIndex C H).surjective.iUnion_comp fun l => range (upperCircle C H l)] at h

/-- **Off the pants of a slide** the capped surface is connected. -/
theorem IsSlidePants.isPreconnected_compl_capped (hp : IsSlidePants H i j p ψ O) :
    IsPreconnected (right C H '' (ψ '' p.pants))ᶜ := by
  obtain ⟨O', hf, hpO', -, hav⟩ := exists_isDisc_right C hp.isDisc hp.subset hp.disjoint_chart
  obtain ⟨ε, hε, hεO⟩ := p.exists_margin hf.isOpen hpO'
  have hcont : ContinuousOn (right C H ∘ ψ) O' := hf.contMDiffOn.continuousOn
  have hform : ∀ a b, Continuous (roundForm a b) := fun a b => by unfold HS.roundForm; fun_prop
  have h1 := p.outLeft_lt
  have h2 := p.old_lt
  have h3 := p.oldRight_lt
  have h4 := p.kept_lt
  have h5 := p.keptRight_lt
  -- a collar of the outer circle
  obtain ⟨r, hr⟩ : ∃ r, r = (p.outRight - p.outLeft) / 2 := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by linarith
  set N : Set ℂ := (fun z => (((p.outLeft + p.outRight) / 2 : ℝ) : ℂ) + z) ''
    (ball 0 (√(r ^ 2 + ε)) \ closedBall 0 r)
  have hN : ∀ z, z ∈ N ↔ 0 < roundForm p.outLeft p.outRight z ∧
      roundForm p.outLeft p.outRight z < ε := fun z => by
    rw [HS.roundForm_eq_norm, ← hr, sub_pos, sub_lt_iff_lt_add', sq_lt_sq₀ hr0 (norm_nonneg _),
      ← Real.lt_sqrt (norm_nonneg _)]
    refine ⟨?_, fun h => ⟨_, ⟨mem_ball_zero_iff.2 h.2, fun h' => h.1.not_ge
      (mem_closedBall_zero_iff.1 h')⟩, add_sub_cancel _ _⟩⟩
    rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
    rw [add_sub_cancel_left]
    exact ⟨not_le.1 fun h => hz' (mem_closedBall_zero_iff.2 h), mem_ball_zero_iff.1 hz⟩
  have hpos : ∀ {z : ℂ}, 0 < roundForm p.outLeft p.outRight z →
      0 < roundForm p.oldLeft p.oldRight z ∧ 0 < roundForm p.keptLeft p.keptRight z := fun h =>
    ⟨not_le.1 fun h' => (roundForm_neg_of_inner h1 h2 (by linarith) h').not_gt h,
      not_le.1 fun h' => (roundForm_neg_of_inner (by linarith) h4 h5 h').not_gt h⟩
  have hNO : N ⊆ O' := fun z hz => by
    obtain ⟨h, h'⟩ := (hN z).1 hz
    exact hεO ⟨h'.le, by linarith [(hpos h).1], by linarith [(hpos h).2]⟩
  refine isPreconnected_compl_of_collar (B := circleSet (upperCircle C H))
    (N := right C H ∘ ψ '' N) (isPreconnected_compl_upperCircle C H).1 (dense_compl_upperCircle C H)
    (hp.isCompact_capped C p.isCompact_pants.isClosed Subset.rfl).isClosed
    (((Stab.isPreconnected_annulus_of_nonneg hr0).image _ (by fun_prop)).image _ (hcont.mono hNO))
    ?_ ?_
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨_, ⟨z', hz', rfl⟩, e⟩
    exact ((hN z).1 hz).1.not_ge (hf.injOn (hpO' hz') (hNO hz) e ▸ hz').1
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hB
    have hmem : ∀ {m : Fin H.genus}, ψ z ∉ range (H.beta m) := fun {m} ⟨t, ht⟩ =>
      hB (mem_iUnion.2 ⟨.inr m, t, congrArg (right C H) ht⟩)
    have hz2 : 0 < roundForm p.oldLeft p.oldRight z := hz.2.1.lt_of_ne fun h =>
      hmem (hp.old ▸ mem_image_of_mem ψ h.symm)
    have hz3 : 0 < roundForm p.keptLeft p.keptRight z := hz.2.2.lt_of_ne fun h =>
      hmem (hp.kept ▸ mem_image_of_mem ψ h.symm)
    refine mem_of_superset ((hf.isOpen_image (hf.isOpen.inter ((isOpen_lt (hform _ _)
      continuous_const).inter ((isOpen_lt continuous_const (hform _ _)).inter
      (isOpen_lt continuous_const (hform _ _))))) inter_subset_left).mem_nhds
      ⟨z, ⟨hpO' hz, hz.1.trans_lt hε, hz2, hz3⟩, rfl⟩) ?_
    rintro _ ⟨v, ⟨-, hv1, hv2, hv3⟩, rfl⟩
    rcases le_or_gt (roundForm p.outLeft p.outRight v) 0 with h | h
    · exact .inl ⟨_, ⟨v, ⟨h, hv2.le, hv3.le⟩, rfl⟩, rfl⟩
    · exact .inr ⟨v, (hN v).2 ⟨h, hv1⟩, rfl⟩

/-- **Pants with a smaller outer circle**: `q` has the holes of `p`, and its outer circle is inside
that of `p`. -/
structure IsInner (q p : PantsShape) : Prop where
  /-- The left end of the first hole. -/
  oldLeft : q.oldLeft = p.oldLeft
  /-- The right end of the first hole. -/
  oldRight : q.oldRight = p.oldRight
  /-- The left end of the second hole. -/
  keptLeft : q.keptLeft = p.keptLeft
  /-- The right end of the second hole. -/
  keptRight : q.keptRight = p.keptRight
  /-- The left end of the outer circle. -/
  outLeft_lt : p.outLeft < q.outLeft
  /-- The right end of the outer circle. -/
  outRight_lt : q.outRight < p.outRight

/-- There are pants with a smaller outer circle. -/
theorem exists_isInner (p : PantsShape) : ∃ q, IsInner q p := by
  have h1 := p.outLeft_lt
  have h5 := p.keptRight_lt
  exact ⟨⟨(p.outLeft + p.oldLeft) / 2, p.oldLeft, p.oldRight, p.keptLeft, p.keptRight,
    (p.keptRight + p.outRight) / 2, by linarith, p.old_lt, p.oldRight_lt, p.kept_lt, by linarith⟩,
    rfl, rfl, rfl, rfl, by simp only; linarith, by simp only; linarith⟩

namespace IsInner

variable (hq : IsInner q p)
include hq

/-- Between two outer circles there is a third one. -/
theorem exists_between : ∃ q', IsInner q q' ∧ IsInner q' p := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq
  have h7 := p.outLeft_lt
  have h8 := p.keptRight_lt
  have h9 := q.outLeft_lt
  have h10 := q.keptRight_lt
  exact ⟨⟨(p.outLeft + q.outLeft) / 2, p.oldLeft, p.oldRight, p.keptLeft, p.keptRight,
    (q.outRight + p.outRight) / 2, by linarith, p.old_lt, p.oldRight_lt, p.kept_lt, by linarith⟩,
    ⟨h1, h2, h3, h4, by simp only; linarith, by simp only; linarith⟩,
    rfl, rfl, rfl, rfl, by simp only; linarith, by simp only; linarith⟩

/-- The smaller pants are inside the larger outer circle. -/
theorem roundForm_neg {z : ℂ} (hz : z ∈ q.pants) : roundForm p.outLeft p.outRight z < 0 :=
  roundForm_neg_of_inner hq.outLeft_lt (by linarith [q.outLeft_lt, q.old_lt, q.oldRight_lt,
    q.kept_lt, q.keptRight_lt]) hq.outRight_lt hz.1

/-- The smaller pants are in the larger ones. -/
theorem pants_subset : q.pants ⊆ p.pants := fun _ hz =>
  ⟨(hq.roundForm_neg hz).le, hq.oldLeft ▸ hq.oldRight ▸ hz.2.1, hq.keptLeft ▸ hq.keptRight ▸ hz.2.2⟩

end IsInner

/-- The two circles are in the pants. -/
theorem IsSlidePants.range_subset_capped (hp : IsSlidePants H i j p ψ O) :
    range (betaFamily C H i) ∪ range (betaFamily C H j) ⊆ right C H '' (ψ '' p.pants) := by
  have key : ∀ {a b : ℝ} {m : Fin H.genus}, ψ '' roundCircle a b = range (H.beta m) →
      roundCircle a b ⊆ p.pants → range (betaFamily C H m) ⊆ right C H '' (ψ '' p.pants) := by
    intro a b m h hab
    rw [betaFamily, range_comp, ← h]
    exact image_mono (image_mono hab)
  exact union_subset (key hp.old fun _ hz => (mem_pants_of_mem_old hz).1)
    (key hp.kept fun _ hz => (mem_pants_of_mem_kept hz).1)

/-- The pants end at the two circles and at their outer circle. -/
theorem IsSlidePants.frontier_capped_subset (hp : IsSlidePants H i j p ψ O) :
    frontier (right C H '' (ψ '' p.pants)) ⊆ range (betaFamily C H i) ∪ range (betaFamily C H j) ∪
      right C H '' (ψ '' roundCircle p.outLeft p.outRight) := by
  rintro _ hz
  have hK := (hp.isCompact_capped C p.isCompact_pants.isClosed Subset.rfl).isClosed
  obtain ⟨_, ⟨z, hzp, rfl⟩, rfl⟩ := hK.frontier_subset hz
  by_contra! h
  have hmem : ∀ {m : Fin H.genus} {a b : ℝ}, ψ '' roundCircle a b = range (H.beta m) →
      z ∈ roundCircle a b → right C H (ψ z) ∈ range (betaFamily C H m) := fun h hz => by
    rw [betaFamily, range_comp, ← h]
    exact mem_image_of_mem _ (mem_image_of_mem _ hz)
  refine hz.2 (interior_maximal (image_mono (image_mono (openPants_subset p)))
    (hp.isOpen_capped C) ⟨_, ⟨z, ⟨hzp.1.lt_of_ne fun e => h ?_, hzp.2.1.lt_of_ne fun e => h ?_,
      hzp.2.2.lt_of_ne fun e => h ?_⟩, rfl⟩, rfl⟩)
  · exact .inr ⟨_, ⟨z, e, rfl⟩, rfl⟩
  · exact .inl (.inl (hmem hp.old e.symm))
  · exact .inl (.inr (hmem hp.kept e.symm))

/-- **The pants of a slide can be made wider** at their outer circle. -/
theorem IsSlidePants.isWider (hp : IsSlidePants H i j p ψ O) (hq : IsInner q p) :
    IsWider (betaFamily C H) i j (right C H '' (ψ '' q.pants)) (right C H '' (ψ '' p.pants)) where
  subset := image_mono (image_mono hq.pants_subset)
  subset_outer := hp.capped_subset_outer C
  isClosed := (hp.isCompact_capped C p.isCompact_pants.isClosed Subset.rfl).isClosed
  isPreconnected_compl := hp.isPreconnected_compl_capped C
  circles_subset := (hp.shrink hq.pants_subset hq.oldLeft hq.oldRight hq.keptLeft
    hq.keptRight).range_subset_capped C
  exists_rim := by
    obtain ⟨O', hf, hpO', -, hav⟩ := exists_isDisc_right C hp.isDisc hp.subset hp.disjoint_chart
    have hsub : roundCircle p.outLeft p.outRight ⊆ p.pants := fun _ hz =>
      (mem_pants_of_mem_outer hz).1
    have hcl : IsClosed (roundCircle p.outLeft p.outRight) :=
      isClosed_eq (by unfold HS.roundForm; fun_prop) continuous_const
    refine ⟨right C H '' (ψ '' roundCircle p.outLeft p.outRight),
      (hp.isCompact_capped C hcl hsub).isClosed, ?_, hp.frontier_capped_subset C⟩
    rw [← image_comp, ← image_comp, Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
    exact (hq.roundForm_neg hz).ne
      (hf.injOn (hpO' (hsub hz')) (hpO' (hq.pants_subset hz)) e ▸ hz')

end FurtherProofs.BorderedSlides

end
