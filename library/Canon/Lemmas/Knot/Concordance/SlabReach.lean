/-
Slabs of a function on the periodic strip reach their levels.
-/
import Canon.Lemmas.Knot.Concordance.AnnulusSlicing
import Canon.Lemmas.Knot.Concordance.SlabJoined
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Paths in the slabs of a function on the periodic strip

Let `g` be a function on the plane which is invariant under the deck translations and let `a`,
`b` be regular values.  Near each of its points the slab `a ≤ g ≤ b` is connected by paths.  So
the points joined to a given one form a closed and relatively open part of the slab, and they
contain a highest and a lowest point: the slab component of a point reaches the upper level
unless it contains a local maximum, and the lower level unless it contains a local minimum.

## Main results

* `Knot.eventually_slabJoined`: slabs between regular values are locally connected by paths.
* `Knot.exists_slabJoined_right`, `Knot.exists_slabJoined_left`: a point of a slab is joined to
  the upper level or to a local maximum, and to the lower level or to a local minimum.
* `Knot.IsAnnulusHeight.iff_of_mem_connectedComponentIn`: a locally constant property of the
  points of a slab is constant over each component of the slab of the annulus.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Knot

variable {g : ℝ × ℝ → ℝ} {a b : ℝ}

/-- A point of a segment which lies in a set where `g` takes values in `[a, b]` is joined to its
end points. -/
private theorem slabJoined_segment {x y : ℝ × ℝ}
    (h : ∀ r ∈ Icc (0 : ℝ) 1, g (x + r • (y - x)) ∈ Icc a b) : SlabJoined g a b x y :=
  SlabJoined.of_path (δ := fun r => x + r • (y - x)) (by fun_prop) h (by simp) (by simp)

/-- Near a regular point of the lower level the slab is connected by paths. -/
private theorem eventually_slabJoined_lower (hg : ContDiff ℝ 1 g)
    (hper : ∀ x (k : ℤ), g (x + deck k) = g x) (hab : a < b) {x : ℝ × ℝ} (hx : g x = a)
    (hreg : fderiv ℝ g x ≠ 0) :
    ∀ᶠ y in 𝓝 x, g y ∈ Icc a b → SlabJoined g a b x y := by
  obtain ⟨v, hv⟩ : ∃ v, 0 < fderiv ℝ g x v := by
    by_contra! hcon
    refine hreg (ContinuousLinearMap.ext fun v => le_antisymm (hcon v) ?_)
    have := hcon (-v)
    rw [map_neg] at this
    simpa using neg_nonpos.1 this
  have hdc : Continuous fun z => fderiv ℝ g z v :=
    (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ z ∈ Metric.ball x ε, 0 < fderiv ℝ g z v ∧ g z < b := by
    have h1 : ∀ᶠ z in 𝓝 x, 0 < fderiv ℝ g z v ∧ g z < b :=
      (hdc.continuousAt.eventually (lt_mem_nhds hv)).and
        (hg.continuous.continuousAt.eventually (gt_mem_nhds (hx ▸ hab)))
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 h1
    exact ⟨ε, hε, h⟩
  -- the height increases along a short segment in the direction `v`
  have hrise : ∀ y w : ℝ × ℝ, y ∈ Metric.ball x ε → y + w ∈ Metric.ball x ε →
      (∃ s : ℝ, 0 < s ∧ w = s • v) →
      StrictMonoOn (fun r : ℝ => g (y + r • w)) (Icc 0 1) ∧
        ∀ r ∈ Icc (0 : ℝ) 1, y + r • w ∈ Metric.ball x ε := by
    rintro y _ hy hyw ⟨s, hs, rfl⟩
    have hseg : ∀ r ∈ Icc (0 : ℝ) 1, y + r • (s • v) ∈ Metric.ball x ε := by
      intro r hr
      simpa using (convex_ball x ε).add_smul_sub_mem hy hyw hr
    refine ⟨strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (hg.continuous.comp (by fun_prop)).continuousOn fun r hr => ?_, hseg⟩
    rw [interior_Icc] at hr
    have h1 : HasDerivAt (fun r : ℝ => y + r • (s • v)) (s • v) r := by
      simpa using ((hasDerivAt_id r).smul_const (s • v)).const_add y
    have h2 : HasDerivAt (fun r : ℝ => g (y + r • (s • v)))
        (fderiv ℝ g (y + r • (s • v)) (s • v)) r :=
      ((hg.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt r h1
    rw [h2.deriv, map_smul, smul_eq_mul]
    exact mul_pos hs (hball _ (hseg r (Ioo_subset_Icc_self hr))).1
  obtain ⟨s, hs, hsε⟩ : ∃ s : ℝ, 0 < s ∧ x + s • v ∈ Metric.ball x ε := by
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • v ∈ Metric.ball x ε := by
      refine nhdsWithin_le_nhds ((Continuous.continuousAt (by fun_prop)).eventually_mem ?_)
      simpa using Metric.ball_mem_nhds x hε
    obtain ⟨s, hs, hs'⟩ := (eventually_mem_nhdsWithin.and h1).exists
    exact ⟨s, hs, hs'⟩
  have hx0 : x ∈ Metric.ball x ε := Metric.mem_ball_self hε
  obtain ⟨hmonox, hsegx⟩ := hrise x _ hx0 hsε ⟨s, hs, rfl⟩
  have hgs : a < g (x + s • v) := by
    have h := hmonox (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
    simpa [hx] using h
  obtain ⟨δ, hδ, hW⟩ : ∃ δ > 0, ∀ z ∈ Metric.ball (x + s • v) δ,
      z ∈ Metric.ball x ε ∧ a < g z := by
    have h1 : ∀ᶠ z in 𝓝 (x + s • v), z ∈ Metric.ball x ε ∧ a < g z :=
      (Metric.isOpen_ball.eventually_mem hsε).and
        (hg.continuous.continuousAt.eventually (lt_mem_nhds hgs))
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 h1
    exact ⟨δ, hδ, h⟩
  have h2 : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball x ε ∧ y + s • v ∈ Metric.ball (x + s • v) δ :=
    (Metric.isOpen_ball.eventually_mem hx0).and
      ((Continuous.continuousAt (by fun_prop)).eventually (Metric.ball_mem_nhds _ hδ))
  filter_upwards [h2] with y hy hyI
  -- up from a point of the lower half of the segment
  have hup : ∀ y : ℝ × ℝ, y ∈ Metric.ball x ε → y + s • v ∈ Metric.ball x ε → g y ∈ Icc a b →
      SlabJoined g a b y (y + s • v) := by
    intro y hy hys hyI
    obtain ⟨hmono, hseg⟩ := hrise y _ hy hys ⟨s, hs, rfl⟩
    refine slabJoined_segment fun r hr => ?_
    rw [add_sub_cancel_left]
    refine ⟨?_, (hball _ (hseg r hr)).2.le⟩
    have h := hmono.monotoneOn (left_mem_Icc.2 zero_le_one) hr hr.1
    simp only [zero_smul, add_zero] at h
    exact hyI.1.trans h
  refine ((hup x hx0 hsε (by rw [hx]; exact ⟨le_rfl, hab.le⟩)).trans hper
    (slabJoined_segment fun r hr => ?_)).trans hper
    ((hup y hy.1 (hW _ hy.2).1 hyI).symm hper)
  obtain ⟨h3, h4⟩ := hW _ ((convex_ball (x + s • v) δ).add_smul_sub_mem
    (Metric.mem_ball_self hδ) hy.2 hr)
  exact ⟨h4.le, (hball _ h3).2.le⟩

/-- Joined in a slab of `g` is joined in the opposite slab of `-g`. -/
theorem slabJoined_neg_iff {p q : ℝ × ℝ} :
    SlabJoined (-g) (-b) (-a) p q ↔ SlabJoined g a b p q := by
  constructor <;> intro h <;> refine h.of_forall_mem fun x hx => ?_ <;>
    simp only [Pi.neg_apply, mem_Icc] at hx ⊢ <;> constructor <;> linarith [hx.1, hx.2]

/-- **Slabs are locally connected by paths.**  Let `a < b`.  Near a point of the slab
`a ≤ g ≤ b` which is not a critical point of value `a` or `b`, every point of the slab is joined
to it inside the slab. -/
theorem eventually_slabJoined (hg : ContDiff ℝ 1 g) (hper : ∀ x (k : ℤ), g (x + deck k) = g x)
    (hab : a < b) (hreg : ∀ x, fderiv ℝ g x = 0 → g x ≠ a ∧ g x ≠ b) {x : ℝ × ℝ}
    (hx : g x ∈ Icc a b) : ∀ᶠ y in 𝓝 x, g y ∈ Icc a b → SlabJoined g a b x y := by
  rcases hx.1.eq_or_lt with ha | ha
  · exact eventually_slabJoined_lower hg hper hab ha.symm fun h => (hreg x h).1 ha.symm
  rcases hx.2.eq_or_lt with hb | hb
  · have h := eventually_slabJoined_lower (g := -g) (a := -b) (b := -a) hg.neg
      (fun x k => by simp [hper]) (neg_lt_neg hab) (x := x) (by simp [hb])
      (by rw [fderiv_neg]; exact fun h => (hreg x (neg_eq_zero.1 h)).2 hb)
    filter_upwards [h] with y hy hyI
    refine slabJoined_neg_iff.1 (hy ?_)
    simp only [Pi.neg_apply, mem_Icc]
    exact ⟨neg_le_neg hyI.2, neg_le_neg hyI.1⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hg.continuous.continuousAt.eventually (Ioo_mem_nhds ha hb))
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy _
  refine slabJoined_segment fun r hr => Ioo_subset_Icc_self (hball _ ?_)
  exact (convex_ball x ε).add_smul_sub_mem (Metric.mem_ball_self hε) hy hr

/-- The points of a slab with a locally constant property form a closed set. -/
theorem isClosed_setOf_slab_and (hg : Continuous g) {P : ℝ × ℝ → Prop}
    (h : ∀ x, g x ∈ Icc a b → ∀ᶠ y in 𝓝 x, g y ∈ Icc a b → (P y ↔ P x)) :
    IsClosed {x | g x ∈ Icc a b ∧ P x} := by
  refine isClosed_of_closure_subset fun x hx => ?_
  have hxI : g x ∈ Icc a b := closure_minimal (fun y hy => hy.1) (isClosed_Icc.preimage hg) hx
  obtain ⟨y, ⟨hyI, hy⟩, hyiff⟩ :=
    ((mem_closure_iff_frequently.1 hx).and_eventually (h x hxI)).exists
  exact ⟨hxI, (hyiff hyI).1 hy⟩

/-- Being joined to a fixed point is locally constant on a slab between regular values. -/
theorem eventually_slabJoined_iff (hg : ContDiff ℝ 1 g)
    (hper : ∀ x (k : ℤ), g (x + deck k) = g x) (hab : a < b)
    (hreg : ∀ x, fderiv ℝ g x = 0 → g x ≠ a ∧ g x ≠ b) (p : ℝ × ℝ) {x : ℝ × ℝ}
    (hx : g x ∈ Icc a b) :
    ∀ᶠ y in 𝓝 x, g y ∈ Icc a b → (SlabJoined g a b p y ↔ SlabJoined g a b p x) := by
  filter_upwards [eventually_slabJoined hg hper hab hreg hx] with y hy hyI
  exact ⟨fun h => h.trans hper ((hy hyI).symm hper), fun h => h.trans hper (hy hyI)⟩

/-- A deck translate of a point in the fundamental domain `[0, 2 π)`. -/
private theorem exists_add_deck_fst_mem_Ico (x : ℝ × ℝ) :
    ∃ k : ℤ, (x + deck k).1 ∈ Ico 0 (2 * Real.pi) := by
  refine ⟨-toIcoDiv Real.two_pi_pos 0 x.1, ?_⟩
  have h := sub_toIcoDiv_zsmul_mem_Ico Real.two_pi_pos 0 x.1
  rw [zero_add, zsmul_eq_mul] at h
  simp only [Prod.fst_add, deck_fst, Int.cast_neg]
  rwa [neg_mul, ← sub_eq_add_neg]

/-- **A slab reaches its upper level.**  Let the slab `a ≤ g ≤ b` lie in the closed strip
`0 ≤ u ≤ 1` and let `a` and `b` be regular values.  A point of the slab is joined to a point of
the upper level, or to a local maximum in the interior of the slab. -/
theorem exists_slabJoined_right (hg : ContDiff ℝ 1 g)
    (hper : ∀ x (k : ℤ), g (x + deck k) = g x)
    (hstrip : ∀ x, g x ∈ Icc a b → x.2 ∈ Icc (0 : ℝ) 1)
    (hreg : ∀ x, fderiv ℝ g x = 0 → g x ≠ a ∧ g x ≠ b) {p : ℝ × ℝ} (hp : g p ∈ Icc a b) :
    (∃ q, g q = b ∧ SlabJoined g a b p q) ∨
      ∃ q, fderiv ℝ g q = 0 ∧ IsLocalMax g q ∧ g q ∈ Ioo a b ∧ SlabJoined g a b p q := by
  rcases hp.2.eq_or_lt with hb | hb
  · exact Or.inl ⟨p, hb, SlabJoined.refl hp⟩
  have hab : a < b := hp.1.trans_lt hb
  obtain ⟨K, hK⟩ : ∃ K : Set (ℝ × ℝ), K = (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1) ∩
      {x | g x ∈ Icc a b ∧ SlabJoined g a b p x} := ⟨_, rfl⟩
  have hKc : IsCompact K := by
    rw [hK]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_setOf_slab_and hg.continuous
      fun x hx => eventually_slabJoined_iff hg hper hab hreg p hx)
  have hmem : ∀ x, g x ∈ Icc a b → SlabJoined g a b p x → ∃ k, x + deck k ∈ K := by
    intro x hx hJ
    obtain ⟨k, hk⟩ := exists_add_deck_fst_mem_Ico x
    refine ⟨k, ?_⟩
    rw [hK]
    exact ⟨⟨Ico_subset_Icc_self hk, hstrip _ (by rw [hper]; exact hx)⟩,
      (by rw [hper]; exact hx : g (x + deck k) ∈ Icc a b), hJ.add_deck_right k⟩
  obtain ⟨k₀, hk₀⟩ := hmem p hp (SlabJoined.refl hp)
  obtain ⟨q, hq, hmax⟩ := hKc.exists_isMaxOn ⟨_, hk₀⟩ hg.continuous.continuousOn
  obtain ⟨-, hqI, hqJ⟩ := (hK ▸ hq : q ∈ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1) ∩
    {x | g x ∈ Icc a b ∧ SlabJoined g a b p x})
  rcases hqI.2.eq_or_lt with hqb | hqb
  · exact Or.inl ⟨q, hqb, hqJ⟩
  have hloc : IsLocalMax g q := by
    filter_upwards [eventually_slabJoined hg hper hab hreg hqI,
      hg.continuous.continuousAt.eventually (gt_mem_nhds hqb)] with y hy hyb
    rcases le_or_gt (g y) (g q) with hle | hlt
    · exact hle
    have hyI : g y ∈ Icc a b := ⟨hqI.1.trans hlt.le, hyb.le⟩
    obtain ⟨k, hk⟩ := hmem y hyI (hqJ.trans hper (hy hyI))
    exact absurd ((hper y k).symm.trans_le (hmax hk)) hlt.not_ge
  exact Or.inr ⟨q, hloc.fderiv_eq_zero, hloc,
    ⟨lt_of_le_of_ne hqI.1 (hreg q hloc.fderiv_eq_zero).1.symm, hqb⟩, hqJ⟩

/-- **A slab reaches its lower level.**  Let the slab `a ≤ g ≤ b` lie in the closed strip
`0 ≤ u ≤ 1` and let `a` and `b` be regular values.  A point of the slab is joined to a point of
the lower level, or to a local minimum in the interior of the slab. -/
theorem exists_slabJoined_left (hg : ContDiff ℝ 1 g)
    (hper : ∀ x (k : ℤ), g (x + deck k) = g x)
    (hstrip : ∀ x, g x ∈ Icc a b → x.2 ∈ Icc (0 : ℝ) 1)
    (hreg : ∀ x, fderiv ℝ g x = 0 → g x ≠ a ∧ g x ≠ b) {p : ℝ × ℝ} (hp : g p ∈ Icc a b) :
    (∃ q, g q = a ∧ SlabJoined g a b p q) ∨
      ∃ q, fderiv ℝ g q = 0 ∧ IsLocalMin g q ∧ g q ∈ Ioo a b ∧ SlabJoined g a b p q := by
  have hI : ∀ x, (-g) x ∈ Icc (-b) (-a) ↔ g x ∈ Icc a b := fun x => by
    simp only [Pi.neg_apply, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rcases exists_slabJoined_right (g := -g) (a := -b) (b := -a) hg.neg
      (fun x k => by simp [hper]) (fun x hx => hstrip x ((hI x).1 hx))
      (fun x hx => by
        rw [fderiv_neg, neg_eq_zero] at hx
        obtain ⟨h1, h2⟩ := hreg x hx
        exact ⟨fun h => h2 (neg_inj.1 h), fun h => h1 (neg_inj.1 h)⟩) ((hI p).2 hp) with
    ⟨q, hq, hJ⟩ | ⟨q, hq0, hloc, hqI, hJ⟩
  · exact Or.inl ⟨q, neg_inj.1 hq, slabJoined_neg_iff.1 hJ⟩
  · rw [fderiv_neg, neg_eq_zero] at hq0
    refine Or.inr ⟨q, hq0, ?_, ⟨neg_lt_neg_iff.1 hqI.2, neg_lt_neg_iff.1 hqI.1⟩,
      slabJoined_neg_iff.1 hJ⟩
    filter_upwards [hloc] with y hy
    exact neg_le_neg_iff.1 hy

namespace IsAnnulusHeight

/-- **Locally constant properties on the components of a slab.**  A property of the points of
the plane which is invariant under the deck translations and locally constant on the slab
`a ≤ g ≤ b`, `0 ≤ a`, `b ≤ 1`, takes one value over each connected component of the slab of the
annulus. -/
theorem iff_of_mem_connectedComponentIn (hg : IsAnnulusHeight g) (ha : 0 ≤ a) (hb : b ≤ 1)
    {P : ℝ × ℝ → Prop} (hP : ∀ x (k : ℤ), P (x + deck k) ↔ P x)
    (hloc : ∀ x, g x ∈ Icc a b → ∀ᶠ y in 𝓝 x, g y ∈ Icc a b → (P y ↔ P x)) {p q : ℝ × ℝ}
    (hp : g p ∈ Icc a b) (hq : g q ∈ Icc a b)
    (hpq : annulusPoint q ∈ connectedComponentIn (annulusFun g ⁻¹' Icc a b) (annulusPoint p)) :
    P q ↔ P p := by
  have hper := hg.apply_add_deck
  have hstrip : ∀ x, g x ∈ Icc a b → x.2 ∈ Icc (0 : ℝ) 1 := fun x hx =>
    hg.snd_mem_Icc_of_mem ⟨ha.trans hx.1, hx.2.trans hb⟩
  have hfun : ∀ x, g x ∈ Icc a b → annulusFun g (annulusPoint x) = g x := fun x hx =>
    hg.annulusFun_annulusPoint (hstrip x hx)
  obtain ⟨C, hC⟩ : ∃ C : (ℝ × ℝ → Prop) → Set (BordismB.cylinder BordismB.circle).carrier,
      C = fun Q => annulusPoint '' ((Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1) ∩
        {x | g x ∈ Icc a b ∧ Q x}) := ⟨_, rfl⟩
  have hclosed : ∀ {Q : ℝ × ℝ → Prop},
      (∀ x, g x ∈ Icc a b → ∀ᶠ y in 𝓝 x, g y ∈ Icc a b → (Q y ↔ Q x)) → IsClosed (C Q) := by
    intro Q hQ
    rw [hC]
    exact (((isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_setOf_slab_and hg.contDiff.continuous hQ)).image
        continuous_annulusPoint).isClosed
  have hmem : ∀ {Q : ℝ × ℝ → Prop}, (∀ x (k : ℤ), Q (x + deck k) ↔ Q x) → ∀ x, g x ∈ Icc a b →
      (annulusPoint x ∈ C Q ↔ Q x) := by
    intro Q hQ x hx
    rw [hC]
    constructor
    · rintro ⟨y, ⟨-, hyI, hyQ⟩, hyx⟩
      obtain ⟨k, rfl⟩ := exists_eq_add_deck_of_annulusPoint_eq (hstrip y hyI) (hstrip x hx) hyx
      exact (hQ x k).1 hyQ
    · intro hxQ
      obtain ⟨k, hk⟩ := exists_add_deck_fst_mem_Ico x
      exact ⟨x + deck k, ⟨⟨Ico_subset_Icc_self hk, hstrip _ (by rw [hper]; exact hx)⟩,
        (by rw [hper]; exact hx : g (x + deck k) ∈ Icc a b), (hQ x k).2 hxQ⟩,
        annulusPoint_add_deck x k⟩
  have hP' : ∀ x (k : ℤ), ¬ P (x + deck k) ↔ ¬ P x := fun x k => not_congr (hP x k)
  obtain ⟨K, hK⟩ : ∃ K, K = connectedComponentIn (annulusFun g ⁻¹' Icc a b) (annulusPoint p) :=
    ⟨_, rfl⟩
  have hpK : annulusPoint p ∈ K := by
    rw [hK]
    exact mem_connectedComponentIn (by rw [mem_preimage, hfun p hp]; exact hp)
  have hlift : ∀ w ∈ K, g (annulusLift 0 w) ∈ Icc a b := by
    intro w hw
    rw [← hg.annulusFun_eq 0 w]
    rw [hK] at hw
    exact connectedComponentIn_subset (annulusFun g ⁻¹' Icc a b) (annulusPoint p) hw
  by_contra hne
  -- the component is covered by the two closed sets
  have hcover : K ⊆ C P ∪ C (fun x => ¬ P x) := fun w hw => by
    rcases em (P (annulusLift 0 w)) with h | h
    · exact Or.inl (annulusPoint_annulusLift 0 w ▸ (hmem hP _ (hlift w hw)).2 h)
    · exact Or.inr (annulusPoint_annulusLift 0 w ▸ (hmem hP' _ (hlift w hw)).2 h)
  have hnoc := hclosed (Q := fun x => ¬ P x) fun x hx => by
    filter_upwards [hloc x hx] with y hy hyI
    exact not_congr (hy hyI)
  have hpre : IsPreconnected K := hK ▸ isPreconnected_connectedComponentIn
  obtain ⟨w, hwK, hw1, hw2⟩ : (K ∩ (C P ∩ C (fun x => ¬ P x))).Nonempty := by
    refine isPreconnected_closed_iff.1 hpre _ _ (hclosed hloc) hnoc hcover ?_ ?_
    · by_cases hPp : P p
      · exact ⟨_, hpK, (hmem hP p hp).2 hPp⟩
      · exact ⟨_, hK ▸ hpq, (hmem hP q hq).2 (by tauto)⟩
    · by_cases hPp : P p
      · exact ⟨_, hK ▸ hpq, (hmem hP' q hq).2 (by tauto)⟩
      · exact ⟨_, hpK, (hmem hP' p hp).2 hPp⟩
  rw [← annulusPoint_annulusLift 0 w] at hw1 hw2
  exact (hmem hP' _ (hlift w hwK)).1 hw2 ((hmem hP _ (hlift w hwK)).1 hw1)

end IsAnnulusHeight

/-- A nondegenerate maximum is not a local minimum. -/
theorem IsMaxAt.not_isLocalMin (hg : ContDiff ℝ 2 g) {p : ℝ × ℝ} (h : IsMaxAt g p) :
    ¬ IsLocalMin g p := by
  intro hmin
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℝ → ℝ, φ = fun s => g (p + s • ((1 : ℝ), (0 : ℝ))) := ⟨_, rfl⟩
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => p + s • ((1 : ℝ), (0 : ℝ))) (1, 0) s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const ((1 : ℝ), (0 : ℝ))).const_add p
  have hd : deriv φ = fun s => fderiv ℝ g (p + s • ((1 : ℝ), (0 : ℝ))) (1, 0) := by
    funext s
    rw [hφdef]
    exact ((hg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s (hline s)).deriv
  have hF1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hd2 : deriv (deriv φ) 0 = fderiv ℝ (fderiv ℝ g) p (1, 0) (1, 0) := by
    rw [hd]
    have h1 := ((hF1.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hline 0)).clm_apply (hasDerivAt_const (0 : ℝ) ((1 : ℝ), (0 : ℝ)))
    simpa using h1.deriv
  have hneg : deriv (deriv φ) 0 < 0 := hd2 ▸ h.2 (1, 0) (by simp)
  have hd0 : deriv φ 0 = 0 := by
    rw [hd]
    simp [h.1]
  have hmax : IsLocalMax φ 0 := isLocalMax_of_deriv_deriv_neg hneg hd0
    (by rw [hφdef]; exact (hg.continuous.comp (by fun_prop)).continuousAt)
  have hmin' : IsLocalMin φ 0 := by
    rw [hφdef]
    exact IsLocalMin.comp_continuous (g := fun s : ℝ => p + s • ((1 : ℝ), (0 : ℝ))) (b := 0)
      (by simpa using hmin) (Continuous.continuousAt (by fun_prop))
  have hev : φ =ᶠ[𝓝 0] fun _ => φ 0 := by
    filter_upwards [hmax, hmin'] with s h1 h2
    exact le_antisymm h1 h2
  have : deriv (deriv φ) 0 = 0 := by
    rw [hev.deriv.deriv_eq]
    simp
  linarith

end Knot
