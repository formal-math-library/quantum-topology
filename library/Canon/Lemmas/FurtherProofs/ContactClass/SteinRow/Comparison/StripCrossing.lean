/-
Circles that connected sets cross in one point do not separate.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.CircleArcs
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.CircleDuals

/-!
# Circles that connected sets cross

A connected set off disjoint circles on a surface that reaches a point of one of them from both
sides joins the sides of this circle.  If there is one for every circle, then the circles do not
separate the surface.

## Main results

* `FurtherProofs.ContactClass.isPreconnected_compl_of_strips`: the complement is connected.
-/

open Set Filter Function Topology FloerAnalysis
open Isotopy (IsBand)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **A connected set that reaches a point from both sides** joins the sides there. -/
theorem hasJoinedSides_of_strip {Z P : Set S} {T : ℝ × ℝ → S} {x : ℝ × ℝ}
    (hT : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ T x)
    (hZ : ∀ᶠ p in 𝓝 x, T p ∈ Z ↔ p.2 = x.2) (hP : IsPreconnected P) (hPZ : Disjoint P Z)
    (hPT : ∀ᶠ u in 𝓝[≠] x.2, T (x.1, u) ∈ P) : HasJoinedSides Z (T x) := by
  obtain ⟨Φ, hx, hΦ⟩ := hT
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hZ.and (Φ.open_source.mem_nhds hx))
  obtain ⟨r, hr, hrP⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hPT)
  obtain ⟨w, hw0, hwε⟩ := exists_between (lt_min hε hr)
  have hrec : ∀ {a b : ℝ}, a ∈ Ioo (x.1 - ε) (x.1 + ε) → b ∈ Ioo (x.2 - ε) (x.2 + ε) →
      (a, b) ∈ Metric.ball x ε := fun {a b} ha hb => by
    rw [← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo]
    exact ⟨ha, hb⟩
  have hpre : ∀ a b : ℝ, Ioo a b ⊆ Ioo (x.2 - ε) (x.2 + ε) →
      IsPreconnected (T '' (Ioo (x.1 - ε) (x.1 + ε) ×ˢ Ioo a b)) := fun a b hab =>
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ fun p hp => by
      have h1 := (hball p (hrec hp.1 (hab hp.2))).2
      refine (ContinuousAt.congr (Φ.contMDiffOn.contMDiffAt
        (Φ.open_source.mem_nhds h1)).continuousAt ?_).continuousWithinAt
      filter_upwards [Φ.open_source.mem_nhds h1] with q hq
      exact (hΦ hq).symm
  have hsub1 : Ioo x.2 (x.2 + ε) ⊆ Ioo (x.2 - ε) (x.2 + ε) := Ioo_subset_Ioo_left
      (sub_le_self _ hε.le)
  have hsub2 : Ioo (x.2 - ε) x.2 ⊆ Ioo (x.2 - ε) (x.2 + ε) := Ioo_subset_Ioo_right
      (le_add_of_nonneg_right hε.le)
  have hx1 : x.1 ∈ Ioo (x.1 - ε) (x.1 + ε) := ⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩
  have hw1 := hwε.trans_le (min_le_left _ _)
  have hw2 := hwε.trans_le (min_le_right _ _)
  have hPw : ∀ u, |u - x.2| < r → u ≠ x.2 → T (x.1, u) ∈ P := fun u hu hne =>
    hrP u (by rwa [Metric.mem_ball, Real.dist_eq]) hne
  have hA : IsPreconnected (T '' (Ioo (x.1 - ε) (x.1 + ε) ×ˢ Ioo x.2 (x.2 + ε)) ∪
      (P ∪ T '' (Ioo (x.1 - ε) (x.1 + ε) ×ˢ Ioo (x.2 - ε) x.2))) := by
    refine IsPreconnected.union' ⟨T (x.1, x.2 + w), mem_image_of_mem _
      ⟨hx1, by simpa using hw0, by simpa using hw1⟩, Or.inl (hPw _ ?_ ?_)⟩ (hpre _ _ hsub1)
      (IsPreconnected.union' ⟨T (x.1, x.2 - w), hPw _ ?_ ?_, mem_image_of_mem _
        ⟨hx1, by simpa using hw1, by simpa using hw0⟩⟩ hP (hpre _ _ hsub2))
    · rwa [add_sub_cancel_left, abs_of_pos hw0]
    · simpa using hw0.ne'
    · rwa [sub_sub_cancel_left, abs_neg, abs_of_pos hw0]
    · simpa using hw0.ne'
  refine ⟨_, ?_, hA, T '' (Ioo (x.1 - ε) (x.1 + ε) ×ˢ Ioo (x.2 - ε) (x.2 + ε)), ?_, ?_⟩
  · rintro _ (⟨p, hp, rfl⟩ | hp | ⟨p, hp, rfl⟩) hz
    · exact hp.2.1.ne' ((hball p (hrec hp.1 (hsub1 hp.2))).1.1 hz)
    · exact disjoint_left.1 hPZ hp hz
    · exact hp.2.2.ne ((hball p (hrec hp.1 (hsub2 hp.2))).1.1 hz)
  · have h1 : Φ '' (Ioo (x.1 - ε) (x.1 + ε) ×ˢ Ioo (x.2 - ε) (x.2 + ε)) ∈ 𝓝 (Φ x) :=
      Φ.toOpenPartialHomeomorph.image_mem_nhds hx (prod_mem_nhds (Ioo_mem_nhds
          (sub_lt_self _ (hw0.trans_le hw1.le))
        (lt_add_of_pos_right _ (hw0.trans_le hw1.le)))
            (Ioo_mem_nhds (sub_lt_self _ (hw0.trans_le hw1.le))
            (lt_add_of_pos_right _ (hw0.trans_le hw1.le))))
    rw [hΦ hx]
    refine mem_of_superset h1 ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hp, hΦ (hball p (hrec hp.1 hp.2)).2⟩
  · rintro _ ⟨⟨p, hp, rfl⟩, hz⟩
    rcases lt_trichotomy p.2 x.2 with h | h | h
    · exact Or.inr (Or.inr (mem_image_of_mem _ ⟨hp.1, hp.2.1, h⟩))
    · exact absurd ((hball p (hrec hp.1 hp.2)).1.2 h) hz
    · exact Or.inl (mem_image_of_mem _ ⟨hp.1, h, hp.2.2⟩)

/-- **Circles that connected sets cross do not separate.** -/
theorem isPreconnected_compl_of_strips [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
    {ι : Type*} [Finite ι] {α : ι → Circle → S}
    (hα : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α i))
    (hdis : Pairwise fun i j => Disjoint (range (α i)) (range (α j))) (h : ∀ i, ∃ (T : ℝ × ℝ → S)
      (x : ℝ × ℝ) (P : Set S), IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ T x ∧
      (∀ᶠ p in 𝓝 x, T p ∈ (⋃ j, range (α j)) ↔ p.2 = x.2) ∧ T x ∈ range (α i) ∧
      IsPreconnected P ∧ Disjoint P (⋃ j, range (α j)) ∧ ∀ᶠ u in 𝓝[≠] x.2, T (x.1, u) ∈ P) :
    IsPreconnected (⋃ i, range (α i))ᶜ := by
  obtain ⟨N, hN, hN0, -, hNα⟩ := exists_isBand_of_circles hα hdis isClosed_empty
    fun i => disjoint_empty _
  refine isPreconnected_compl_of_joinedSides (W := ∅) (empty_subset _)
    (by simpa using isPreconnected_univ) (dense_compl_circles hα hdis) fun p hp _ => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  obtain ⟨T, x, P, hT, hTZ, hTi, hP, hPZ, hPT⟩ := h i
  refine HasJoinedSides.of_isPreconnected (isPreconnected_range (hα i).contMDiff.continuous)
    (fun p ⟨u, hu⟩ => ?_) hTi (hasJoinedSides_of_strip hT hTZ hP hPZ hPT) hi
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  refine ⟨N i, hN i, s, (hN0 i s).trans hu, ?_⟩
  filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.eventually_lt
    continuousAt_const (by simp : |((s, (0 : ℝ)) : ℝ × ℝ).2| < 1)] with z hz
  refine ⟨fun hm => ?_, fun h0 => mem_iUnion.2 ⟨i, (hNα i i z hz).2 ⟨rfl, h0⟩⟩⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hm
  exact ((hNα i j z hz).1 hj).2

end FurtherProofs.ContactClass

end
