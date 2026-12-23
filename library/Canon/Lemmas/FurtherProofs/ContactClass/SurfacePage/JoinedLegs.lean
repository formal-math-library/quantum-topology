/-
Sides of curves on a surface that a circle joins.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.DualMap
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.JoinedSides

/-!
# Sides that a circle joins

The two sides of a curve on a surface are joined off it at all of its points if they are at one.
They are where the curve ends at a circle that it meets only there: one goes round the circle.

## Main results

* `FurtherProofs.ContactClass.eventually_hasJoinedSides_iff`: along a curve.
* `FurtherProofs.ContactClass.eventually_hasJoinedSides_square`: at the end of a curve.
-/

open Set Filter Topology FloerAnalysis
open Isotopy (IsBand)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

section Line

variable {S : Type*} [TopologicalSpace S] {Z : Set S}

/-- **Along a curve.**  Where a closed set is a line in a chart, its sides are joined at all points
or at none. -/
theorem eventually_hasJoinedSides_iff {φ : OpenPartialHomeomorph (ℝ × ℝ) S} {u : ℝ}
    (hu : (u, (0 : ℝ)) ∈ φ.source) (hZ : ∀ᶠ p in 𝓝 (u, (0 : ℝ)), φ p ∈ Z ↔ p.2 = 0) :
    ∀ᶠ v in 𝓝 u, HasJoinedSides Z (φ (v, 0)) ↔ HasJoinedSides Z (φ (u, 0)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hZ.and (φ.open_source.mem_nhds hu))
  rw [← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  have key : ∀ v ∈ Ioo (u - ε) (u + ε), ∀ v' ∈ Ioo (u - ε) (u + ε),
      HasJoinedSides Z (φ (v, 0)) → HasJoinedSides Z (φ (v', 0)) := by
    rintro v hv v' hv' ⟨A, hAZ, hA, N, hN, hNA⟩
    have hside : ∀ J ⊆ Ioo (-ε) ε, IsPreconnected J → 0 ∉ J → 0 ∈ closure J →
        φ '' (Ioo (u - ε) (u + ε) ×ˢ J) ⊆ Zᶜ ∧ IsPreconnected (φ '' (Ioo (u - ε) (u + ε) ×ˢ J)) ∧
          (A ∩ φ '' (Ioo (u - ε) (u + ε) ×ˢ J)).Nonempty := fun J hJ hJc h0 hcl => by
      have hoff : φ '' (Ioo (u - ε) (u + ε) ×ˢ J) ⊆ Zᶜ := by
        rintro _ ⟨p, hp, rfl⟩ hpZ
        exact h0 (((hball p ⟨hp.1, hJ hp.2⟩).1.1 hpZ) ▸ hp.2)
      refine ⟨hoff, (isPreconnected_Ioo.prod hJc).image _
        (φ.continuousOn.mono fun p hp => (hball p ⟨hp.1, hJ hp.2⟩).2), ?_⟩
      have hc : ContinuousAt (fun t : ℝ => φ (v, t)) 0 := ContinuousAt.comp
        (f := fun t : ℝ => (v, t)) (φ.continuousAt (hball (v, 0) ⟨hv, by simp [hε]⟩).2)
        (by fun_prop)
      obtain ⟨t, htN, ht⟩ := mem_closure_iff_nhds.1 hcl _ (hc hN)
      have hm := mem_image_of_mem φ (mk_mem_prod hv ht)
      exact ⟨_, hNA ⟨htN, hoff hm⟩, hm⟩
    obtain ⟨h1, h2, h3⟩ := hside (Ioo 0 ε) (Ioo_subset_Ioo_left (neg_nonpos.2 hε.le))
        isPreconnected_Ioo
      (by simp) (by simp [closure_Ioo hε.ne, hε.le])
    obtain ⟨h4, h5, h6⟩ := hside (Ioo (-ε) 0) (Ioo_subset_Ioo_right hε.le) isPreconnected_Ioo
      (by simp) (by simp [closure_Ioo (neg_neg_iff_pos.2 hε).ne, hε.le])
    refine ⟨_, union_subset (union_subset hAZ h1) h4, IsPreconnected.union'
      (h6.mono (inter_subset_inter_left _ subset_union_left)) (IsPreconnected.union' h3 hA h2) h5,
      φ '' (Ioo (u - ε) (u + ε) ×ˢ Ioo (-ε) ε), (φ.isOpen_image_of_subset_source
        (isOpen_Ioo.prod isOpen_Ioo) fun p hp => (hball p hp).2).mem_nhds
          (mem_image_of_mem φ (mk_mem_prod hv' (by simp [hε]))), ?_⟩
    rintro _ ⟨⟨p, hp, rfl⟩, hpZ⟩
    rcases lt_trichotomy p.2 0 with h | h | h
    · exact Or.inr (mem_image_of_mem φ ⟨hp.1, hp.2.1, h⟩)
    · exact absurd ((hball p hp).1.2 h) hpZ
    · exact Or.inl (Or.inr (mem_image_of_mem φ ⟨hp.1, h, hp.2.2⟩))
  have h0 : u ∈ Ioo (u - ε) (u + ε) := by simp [hε]
  filter_upwards [Ioo_mem_nhds h0.1 h0.2] with v hv using ⟨key v hv u h0, key u h0 v hv⟩

end Line

/-- The part of an interval about zero on one side of it is connected. -/
theorem isPreconnected_halfInterval (r a : ℝ) : IsPreconnected (Ioo (-r) r ∩ {t | 0 < t * a}) :=
  ((convex_Ioo _ _).inter (convex_halfSpace_gt
    ⟨fun x y => add_mul x y a, fun x y => mul_assoc x y a⟩ 0)).isPreconnected

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **At the end of a curve.**  A closed set `K` meets a circle in one point only, near which the
two are the axes of a chart.  Then beside this point a way round the circle joins the sides of
`K`. -/
theorem eventually_hasJoinedSides_square {b : Circle → S}
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b) {K : Set S} (hK : IsClosed K)
    {φ : OpenPartialHomeomorph (ℝ × ℝ) S} {c : ℝ} (hφ : (c, (0 : ℝ)) ∈ φ.source)
    (hc : K ∩ range b = {φ (c, 0)})
    (hloc : ∀ᶠ p in 𝓝 (c, (0 : ℝ)), (φ p ∈ range b ↔ p.2 = 0) ∧ (φ p ∈ K ↔ p.1 = c)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), HasJoinedSides (range b ∪ K) (φ (c, t)) := by
  have hπ := Real.pi_gt_three
  obtain ⟨G, hG, hG0⟩ := DualCore.exists_isBand_core (b := ⟨b, hb.contMDiff.continuous⟩) hb
  have hGb : ∀ s, G (s, 0) = b (Circle.exp s) := hG0
  have hGc := hG.contMDiff.continuous
  have hoffb : ∀ p : ℝ × ℝ, |p.2| < 1 → (G p ∈ range b ↔ p.2 = 0) := fun p hp => by
    refine ⟨fun ⟨u, hu⟩ => ?_, fun h => ⟨Circle.exp p.1, by rw [← hGb, ← h]⟩⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    exact (hG.injective p (θ, 0) hp (by simp) (by rw [hGb, hu])).1
  obtain ⟨u, hu⟩ := (hc.symm.subset rfl).2
  obtain ⟨q, rfl⟩ := Circle.exp_surjective u
  have hq : G (q, 0) = φ (c, 0) := (hGb q).trans hu
  -- the chart
  obtain ⟨r, hr, hbox⟩ := Metric.eventually_nhds_iff_ball.1
    (hloc.and (φ.open_source.mem_nhds hφ))
  rw [← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo, zero_sub, zero_add] at hbox
  set R := Ioo (c - r) (c + r) ×ˢ Ioo (-r) r
  have hRo : IsOpen (φ '' R) := φ.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo)
    fun p hp => (hbox p hp).2
  obtain ⟨η₀, hη₀, hηR⟩ := Metric.eventually_nhds_iff_ball.1 (hGc.continuousAt.eventually
    (hRo.mem_nhds (hq ▸ mem_image_of_mem φ (show (c, (0 : ℝ)) ∈ R by simp [R, hr]))))
  set η := min (η₀ / 2) 1
  have hη : 0 < η := lt_min (half_pos hη₀) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  set ψ : ℝ × ℝ → ℝ × ℝ := fun p => φ.symm (G p)
  set E := Icc (q - η) (q + η) ×ˢ Ioo (-η) η
  have hE : ∀ p ∈ E, ψ p ∈ R ∧ φ (ψ p) = G p := fun p hp => by
    obtain ⟨z, hz, he⟩ := hηR p (by
      have h1 : η < η₀ := (min_le_left _ _).trans_lt (half_lt_self hη₀)
      rw [← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo]
      exact ⟨⟨(sub_lt_sub_left h1 _).trans_le hp.1.1, hp.1.2.trans_lt
          (add_lt_add_of_le_of_lt le_rfl h1)⟩, by linarith
          [hp.2.1],
        lt_add_of_nonneg_of_lt (by norm_num) (hp.2.2.trans_le h1.le)⟩)
    have h1 : ψ p = z := by rw [← φ.left_inv (hbox z hz).2, he]
    exact ⟨h1 ▸ hz, h1 ▸ he⟩
  have hψc : ContinuousOn ψ E := φ.continuousOn_symm.comp hGc.continuousOn fun p hp =>
    (hE p hp).2 ▸ φ.map_source (hbox _ (hE p hp).1).2
  have hψ2 : ∀ p ∈ E, (ψ p).2 = 0 ↔ p.2 = 0 := fun p hp => by
    rw [← (hbox _ (hE p hp).1).1.1, (hE p hp).2, hoffb p ((abs_lt.2 hp.2).trans_le hη1)]
  have hE0 : ∀ s ∈ Icc (q - η) (q + η), (s, (0 : ℝ)) ∈ E := fun s hs => ⟨hs, by simp [hη]⟩
  -- the two ends of the way round the circle
  obtain ⟨s₁, hs₁, s₂, hs₂, h1, h2⟩ : ∃ s₁ ∈ ({q - η, q + η} : Set ℝ), ∃ s₂ ∈
      ({q - η, q + η} : Set ℝ), c < (ψ (s₁, 0)).1 ∧ (ψ (s₂, 0)).1 < c := by
    have hψq : (ψ (q, 0)).1 = c := by
      simp only [ψ, hq, φ.left_inv hφ]
    have hm := ContinuousOn.strictMonoOn_of_injOn_Icc' (f := fun s => (ψ (s, 0)).1)
      (show q - η ≤ q + η from le_add_of_le_of_nonneg (sub_le_self _ hη.le) hη.le)
          (continuous_fst.comp_continuousOn
        (hψc.comp (by fun_prop) hE0)) fun s hs s' hs' he => by
      have h3 : ψ (s, 0) = ψ (s', 0) :=
        Prod.ext he (((hψ2 _ (hE0 s hs)).2 rfl).trans ((hψ2 _ (hE0 s' hs')).2 rfl).symm)
      obtain ⟨-, k, hk⟩ := hG.injective (s, 0) (s', 0) (by simp) (by simp)
        (by rw [← (hE _ (hE0 s hs)).2, h3, (hE _ (hE0 s' hs')).2])
      have h4 : |(k : ℝ)| < 1 := by
        have h5 : |(k : ℝ) * (2 * π)| ≤ 2 := by
          rw [← hk, abs_le]
          constructor <;> simp only <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
        rw [abs_mul, abs_of_pos Real.two_pi_pos] at h5
        nlinarith [abs_nonneg (k : ℝ)]
      rw [Int.abs_lt_one_iff.1 (show |k| < 1 by exact_mod_cast h4), Int.cast_zero, zero_mul] at hk
      exact sub_eq_zero.1 hk
    have ha : q - η ∈ Icc (q - η) (q + η) := ⟨le_rfl, le_add_of_le_of_nonneg (sub_le_self _ hη.le)
        hη.le⟩
    have hb : q + η ∈ Icc (q - η) (q + η) :=
        ⟨le_add_of_le_of_nonneg (sub_le_self _ hη.le) hη.le, le_rfl⟩
    have hq' : q ∈ Icc (q - η) (q + η) := ⟨sub_le_self _ hη.le, le_add_of_nonneg_right hη.le⟩
    rcases hm with hm | hm
    · exact ⟨q + η, by simp, q - η, by simp, hψq.symm.trans_lt (hm hq' hb
        (lt_add_of_pos_right _ hη)),
        (hm ha hq' (sub_lt_self _ hη)).trans_eq hψq⟩
    · exact ⟨q - η, by simp, q + η, by simp, hψq.symm.trans_lt (hm ha hq' (sub_lt_self _ hη)),
        (hm hq' hb (lt_add_of_pos_right _ hη)).trans_eq hψq⟩
  -- a thin strip along the rest of the circle
  have hlong : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s ∈ Icc (q + η) (q + 2 * π - η), G (s, t) ∉ K := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs =>
      (hGc.comp continuous_swap).continuousAt (x := (0, s)) |>.eventually
        (hK.isOpen_compl.mem_nhds fun h => ?_)
    obtain ⟨-, k, hk⟩ := hG.injective (s, 0) (q, 0) (by simp) (by simp)
      ((hc.subset ⟨h, Circle.exp s, (hGb s).symm⟩).trans hq.symm)
    have h3 : (0 : ℝ) < k := by nlinarith [hs.1]
    have h4 : (k : ℝ) < 1 := by nlinarith [hs.2]
    norm_cast at h3 h4
    omega
  have hψt : ∀ s ∈ ({q - η, q + η} : Set ℝ), ContinuousAt (fun t : ℝ => (ψ (s, t)).1) 0 := by
    refine fun s hs => (continuous_fst.comp_continuousOn (hψc.comp (s := Ioo (-η) η)
      (f := fun t : ℝ => (s, t)) (by fun_prop) fun t ht => ⟨?_, ht⟩)).continuousAt
        (Ioo_mem_nhds (neg_lt_zero.2 hη) hη)
    rcases hs with rfl | rfl
    exacts [⟨le_rfl, le_add_of_le_of_nonneg (sub_le_self _ hη.le) hη.le⟩,
        ⟨le_add_of_le_of_nonneg (sub_le_self _ hη.le) hη.le, le_rfl⟩]
  obtain ⟨δ, hδ, hδK⟩ := Metric.eventually_nhds_iff_ball.1 (((hlong.and (Ioo_mem_nhds
    (neg_lt_zero.2 hη) hη)).and ((hψt s₁ hs₁).eventually_const_lt h1)).and
      ((hψt s₂ hs₂).eventually_lt_const h2))
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hδK
  have hW : IsOpen (G '' (Ioo (q - η) (q + η) ×ˢ Ioo (-δ) δ)) :=
    hG.isOpen_image (isOpen_Ioo.prod isOpen_Ioo) fun p hp =>
      (abs_lt.2 (hδK p.2 hp.2).1.1.2).trans_le hη1
  have hφc : ContinuousAt (fun t : ℝ => φ (c, t)) 0 :=
    ContinuousAt.comp (f := fun t : ℝ => (c, t)) (φ.continuousAt hφ) (by fun_prop)
  filter_upwards [nhdsWithin_le_nhds (hφc.eventually (hW.mem_nhds ⟨(q, 0), ⟨⟨sub_lt_self _ hη,
    lt_add_of_pos_right _ hη⟩, by simp [hδ]⟩, hq⟩)), nhdsWithin_le_nhds
        (Ioo_mem_nhds (neg_lt_zero.2 hr) hr),
    self_mem_nhdsWithin] with t' ⟨⟨s₀, t₀⟩, ⟨hs₀, ht₀⟩, he⟩ htr ht'
  have htE : ∀ t ∈ Ioo (-δ) δ, t ∈ Ioo (-η) η := fun t ht => (hδK t ht).1.1.2
  have hp₀ : (s₀, t₀) ∈ E := ⟨Ioo_subset_Icc_self hs₀, htE t₀ ht₀⟩
  have hct : (c, t') ∈ R := ⟨by simp [hr], htr⟩
  have hψ₀ : ψ (s₀, t₀) = (c, t') := by rw [← φ.left_inv (hbox _ hct).2, ← he]
  have ht₀0 : t₀ ≠ 0 := fun h => ht' (by
    have h3 := (hψ2 _ hp₀).2 h
    rwa [hψ₀] at h3)
  -- the side of the circle
  set J := Ioo (-δ) δ ∩ {t | 0 < t * t₀}
  have hJ : t₀ ∈ J := ⟨ht₀, mul_self_pos.2 ht₀0⟩
  have hJ0 : ∀ t ∈ J, t ≠ 0 := by
    rintro t ht rfl
    exact (lt_irrefl (0 : ℝ)) (by simpa using ht.2)
  have hsign : ∀ s ∈ Icc (q - η) (q + η), ∀ t ∈ J, 0 < (ψ (s, t)).2 * t' := fun s hs t ht => by
    by_contra hneg
    obtain ⟨p, hp, hp0⟩ := (isPreconnected_Icc.prod
      (isPreconnected_halfInterval δ t₀)).intermediate_value (a := (s, t)) (b := (s₀, t₀))
      ⟨hs, ht⟩ ⟨hp₀.1, hJ⟩ (f := fun p => (ψ p).2 * t')
      ((continuous_snd.comp_continuousOn (hψc.mono fun p hp => ⟨hp.1, htE _ hp.2.1⟩)).mul
        continuousOn_const) ⟨not_lt.1 hneg, (by
          rw [hψ₀]
          exact (mul_self_pos.2 ht').le)⟩
    exact hJ0 _ hp.2 ((hψ2 p ⟨hp.1, htE _ hp.2.1⟩).1 ((mul_eq_zero.1 hp0).resolve_right ht'))
  set L := G '' (Icc (q + η) (q + 2 * π - η) ×ˢ J)
  set H := Ioo (-r) r ∩ {t | 0 < t * t'}
  have hL : ∀ s ∈ ({q - η, q + η} : Set ℝ), φ (ψ (s, t₀)) ∈ L ∧ ψ (s, t₀) ∈ R ∧
      (ψ (s, t₀)).2 ∈ H := by
    intro s hs
    have hs' : s ∈ Icc (q - η) (q + η) := by
      rcases hs with rfl | rfl
      exacts [⟨le_rfl, le_add_of_le_of_nonneg (sub_le_self _ hη.le) hη.le⟩,
          ⟨le_add_of_le_of_nonneg (sub_le_self _ hη.le) hη.le, le_rfl⟩]
    obtain ⟨h3, h4⟩ := hE (s, t₀) ⟨hs', hp₀.2⟩
    refine ⟨?_, h3, h3.2, hsign s hs' t₀ hJ⟩
    rw [h4]
    rcases hs with rfl | rfl
    · exact ⟨(q - η + 2 * π, t₀), ⟨⟨by linarith, by linarith⟩, hJ⟩, hG.periodic _ _⟩
    · exact ⟨(q + η, t₀), ⟨⟨le_rfl, by linarith⟩, hJ⟩, rfl⟩
  have hRφ : ∀ A ⊆ Ioo (c - r) (c + r), IsPreconnected A → c ∉ A →
      φ '' (A ×ˢ H) ⊆ (range b ∪ K)ᶜ ∧ IsPreconnected (φ '' (A ×ˢ H)) := fun A hA hAc hcA => by
    refine ⟨?_, (hAc.prod (isPreconnected_halfInterval r t')).image _
      (φ.continuousOn.mono fun p hp => (hbox p ⟨hA hp.1, hp.2.1⟩).2)⟩
    rintro _ ⟨p, hp, rfl⟩ h
    have h3 := (hbox p ⟨hA hp.1, hp.2.1⟩).1
    rcases h with h | h
    · have h4 : 0 < p.2 * t' := hp.2.2
      rw [h3.1.1 h, zero_mul] at h4
      exact h4.false
    · exact hcA (h3.2.1 h ▸ hp.1)
  obtain ⟨h3, h4⟩ := hRφ (Ioo c (c + r)) (Ioo_subset_Ioo_left (sub_le_self _ hr.le))
      isPreconnected_Ioo
    (by simp)
  obtain ⟨h5, h6⟩ := hRφ (Ioo (c - r) c) (Ioo_subset_Ioo_right (le_add_of_nonneg_right hr.le))
      isPreconnected_Ioo
    (by simp)
  have hLc : IsPreconnected L :=
    (isPreconnected_Icc.prod (isPreconnected_halfInterval δ t₀)).image _ hGc.continuousOn
  have hLK : L ⊆ (range b ∪ K)ᶜ := by
    rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ h
    have h7 := hδK t ht.1
    exact h.elim (fun h => hJ0 t ht ((hoffb _ ((abs_lt.2 h7.1.1.2).trans_le hη1)).1 h))
      (h7.1.1.1 s hs)
  refine ⟨_, union_subset (union_subset h3 hLK) h5, IsPreconnected.union' ?_
    (IsPreconnected.union' ?_ h4 hLc) h6, φ '' (Ioo (c - r) (c + r) ×ˢ H),
    (φ.isOpen_image_of_subset_source (isOpen_Ioo.prod (isOpen_Ioo.inter (isOpen_lt continuous_const
      (continuous_mul_const t')))) fun p hp => (hbox p ⟨hp.1, hp.2.1⟩).2).mem_nhds
        (mem_image_of_mem φ ⟨hct.1, htr, mul_self_pos.2 ht'⟩), ?_⟩
  · obtain ⟨h7, h8, h9⟩ := hL s₂ hs₂
    exact ⟨_, Or.inr h7, mem_image_of_mem φ ⟨⟨h8.1.1, (hδK t₀ ht₀).2⟩, h9⟩⟩
  · obtain ⟨h7, h8, h9⟩ := hL s₁ hs₁
    exact ⟨_, mem_image_of_mem φ ⟨⟨(hδK t₀ ht₀).1.2, h8.1.2⟩, h9⟩, h7⟩
  · rintro _ ⟨⟨p, hp, rfl⟩, hpZ⟩
    rcases lt_trichotomy p.1 c with h | h | h
    · exact Or.inr (mem_image_of_mem φ ⟨⟨hp.1.1, h⟩, hp.2⟩)
    · exact absurd (Or.inr ((hbox p ⟨hp.1, hp.2.1⟩).1.2.2 h)) hpZ
    · exact Or.inl (Or.inl (mem_image_of_mem φ ⟨⟨h, hp.1.2⟩, hp.2⟩))

end FurtherProofs.ContactClass
