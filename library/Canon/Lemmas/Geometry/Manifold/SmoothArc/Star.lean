import Canon.Geometry.Manifold.SmoothArc
import Mathlib.Topology.Order.IntermediateValue

/-!
# The number of arcs of a star is determined

Two stars of smooth arcs of the same subset at the same point have the same number of arcs. The
proof compares germs: a short initial piece of an arc of the first star, with its starting point
removed, is connected, hence lies in a single arc of the second star, and two different arcs
of the first star cannot land in the same arc of the second, since both would fill an initial
piece of it.
-/

open Set Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace Manifold

/-- A smooth embedded arc is continuous on its set of parameters. -/
theorem IsSmoothArcOn.continuousOn {γ : ℝ → M} {J : Set ℝ} (h : IsSmoothArcOn I γ J) :
    ContinuousOn γ J :=
  h.1.continuousOn

/-- A smooth embedded arc is injective on its set of parameters. -/
theorem IsSmoothArcOn.injOn {γ : ℝ → M} {J : Set ℝ} (h : IsSmoothArcOn I γ J) : InjOn γ J := by
  intro s hs t ht hst
  have := h.2.2.injective (a₁ := ⟨s, hs⟩) (a₂ := ⟨t, ht⟩) hst
  exact congrArg Subtype.val this

/-- A preconnected nonempty set covered by finitely many closed sets, no two of which meet inside
it, lies in one of them. -/
theorem exists_subset_of_isPreconnected_of_finite_closed_cover {X ι : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsPreconnected s) (hne : s.Nonempty) (F : Finset ι) (B : ι → Set X)
    (hB : ∀ j ∈ F, IsClosed (B j)) (hcov : s ⊆ ⋃ j ∈ F, B j)
    (hdisj : ∀ j ∈ F, ∀ k ∈ F, j ≠ k → s ∩ (B j ∩ B k) = ∅) : ∃ j ∈ F, s ⊆ B j := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hne
    have := hcov hx
    simp at this
  | insert a F ha ih =>
    have hclosed : IsClosed (⋃ j ∈ F, B j) :=
      F.finite_toSet.isClosed_biUnion fun j hj => hB j (Finset.mem_insert_of_mem hj)
    have hcov' : s ⊆ B a ∪ ⋃ j ∈ F, B j := by
      intro x hx
      have := hcov hx
      simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_union] at this
      exact this
    have hd : s ∩ (B a ∩ ⋃ j ∈ F, B j) = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_iUnion, exists_prop, mem_empty_iff_false, iff_false, not_and,
        not_exists]
      intro hx hxa j hj hxj
      have hne' : a ≠ j := fun h => ha (h ▸ hj)
      have := hdisj a (Finset.mem_insert_self a F) j (Finset.mem_insert_of_mem hj) hne'
      exact (this ▸ (⟨hx, hxa, hxj⟩ : x ∈ s ∩ (B a ∩ B j)) : x ∈ (∅ : Set X))
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hs) _ _
      (hB a (Finset.mem_insert_self a F)) hclosed hcov' hd with h | h
    · exact ⟨a, Finset.mem_insert_self a F, h⟩
    · obtain ⟨j, hj, hsub⟩ := ih (fun j hj => hB j (Finset.mem_insert_of_mem hj)) h
        fun j hj k hk hjk =>
          hdisj j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk
      exact ⟨j, Finset.mem_insert_of_mem hj, hsub⟩

variable [T2Space M]

/-- A star of `n` arcs and a star of `m` arcs of the same set at the same point satisfy
`n ≤ m`. -/
theorem HasStarAt.le {Γ V : Set M} {v : M} {n m : ℕ} (hn : HasStarAt I Γ V v n)
    (hm : HasStarAt I Γ V v m) : n ≤ m := by
  obtain ⟨γ, hγ, hγd, -, hγΓ⟩ := hn
  obtain ⟨δ, hδ, hδd, hδnhds, -⟩ := hm
  have hγc : ∀ i, ContinuousOn (γ i) (Icc 0 1) := fun i => (hγ i).2.continuousOn
  have hγi : ∀ i, InjOn (γ i) (Icc 0 1) := fun i => (hγ i).2.injOn
  have hδc : ∀ j, ContinuousOn (δ j) (Icc 0 1) := fun j => (hδ j).2.continuousOn
  have hδi : ∀ j, InjOn (δ j) (Icc 0 1) := fun j => (hδ j).2.injOn
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- the arcs of the first star leave `v` at once
  have hγne : ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ≠ v := by
    intro i t ht h
    have := hγi i ⟨ht.1.le, ht.2⟩ h0 (h.trans (hγ i).1.symm)
    exact ht.1.ne' this
  have hγmem : ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ∈ Γ := by
    intro i t ht
    exact (hγΓ ⟨mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨ht.1.le, ht.2⟩⟩, hγne i t ht⟩).1
  -- a short initial piece of each arc of the first star lies in the second star
  have hε : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ γ i '' Ioc 0 ε ⊆ ⋃ j, δ j '' Icc 0 1 := by
    intro i
    have hcw : ContinuousWithinAt (γ i) (Ioc 0 1) 0 :=
      ((hγc i) 0 h0).mono Ioc_subset_Icc_self
    have htend : Filter.Tendsto (γ i) (𝓝[Ioc 0 1] 0) (𝓝[Γ] v) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := hcw.tendsto
        rwa [(hγ i).1] at this
      · filter_upwards [self_mem_nhdsWithin] with t ht using hγmem i t ht
    have hpre := htend hδnhds
    rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at hpre
    obtain ⟨ε, hεpos, hεsub⟩ := hpre
    refine ⟨min (ε / 2) 1, lt_min (half_pos hεpos) one_pos, min_le_right _ _, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
    have htb : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_of_le_of_lt (ht.2.trans (min_le_left _ _)) (half_lt_self hεpos)
    have := hεsub ⟨htb, ht1⟩
    rcases this with h | h
    · exact absurd h (hγne i t ht1)
    · exact h
  choose ε hεpos hεle hεsub using hε
  -- the arcs of the second star are closed sets
  have hBclosed : ∀ j, IsClosed (δ j '' Icc 0 1) := fun j =>
    (isCompact_Icc.image_of_continuousOn (hδc j)).isClosed
  -- each initial piece lies in a single arc of the second star
  have hpick : ∀ i, ∃ j, γ i '' Ioc 0 (ε i) ⊆ δ j '' Icc 0 1 := by
    intro i
    have hsubIcc : Ioc 0 (ε i) ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1.le, ht.2.trans (hεle i)⟩
    have hpc : IsPreconnected (γ i '' Ioc 0 (ε i)) :=
      isPreconnected_Ioc.image _ ((hγc i).mono hsubIcc)
    have hne : (γ i '' Ioc 0 (ε i)).Nonempty :=
      ⟨_, mem_image_of_mem _ ⟨hεpos i, le_rfl⟩⟩
    have hvn : v ∉ γ i '' Ioc 0 (ε i) := by
      rintro ⟨t, ht, h⟩
      exact hγne i t ⟨ht.1, ht.2.trans (hεle i)⟩ h
    obtain ⟨j, -, hj⟩ := exists_subset_of_isPreconnected_of_finite_closed_cover hpc hne
      Finset.univ (fun j => δ j '' Icc 0 1) (fun j _ => hBclosed j)
      (by simpa using hεsub i) (by
        intro j _ k _ hjk
        ext x
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro hx hxj hxk
        have hxv : x ∈ δ j '' Icc 0 1 ∩ δ k '' Icc 0 1 := ⟨hxj, hxk⟩
        rw [hδd j k hjk, mem_singleton_iff] at hxv
        exact hvn (hxv ▸ hx))
    exact ⟨j, hj⟩
  choose σ hσ using hpick
  -- the choice of the arc is injective
  have hinj : Function.Injective σ := by
    intro i i' hii'
    by_contra hne
    set j := σ i with hj
    -- the parameters of the arc `δ j` landing in the two initial pieces
    let P : Fin n → Set ℝ := fun k => {s | s ∈ Icc (0 : ℝ) 1 ∧ δ j s ∈ γ k '' Ioc 0 (ε k)}
    have himg : ∀ k, σ k = j → δ j '' P k = γ k '' Ioc 0 (ε k) := by
      intro k hk
      apply Subset.antisymm
      · rintro _ ⟨s, hs, rfl⟩
        exact hs.2
      · intro x hx
        obtain ⟨s, hs, rfl⟩ := (hk ▸ hσ k) hx
        exact ⟨s, ⟨hs, hx⟩, rfl⟩
    have hPpc : ∀ k, σ k = j → IsPreconnected (P k) := by
      intro k hk
      have hsubIcc : Ioc 0 (ε k) ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1.le, ht.2.trans (hεle k)⟩
      have hpc : IsPreconnected (γ k '' Ioc 0 (ε k)) :=
        isPreconnected_Ioc.image _ ((hγc k).mono hsubIcc)
      have hind := (hδ j).2.2.2.isInducing
      have hpre : IsPreconnected ((Icc (0 : ℝ) 1).domRestrict (δ j) ⁻¹' (γ k '' Ioc 0 (ε k))) := by
        rw [← hind.isPreconnected_image]
        have : (Icc (0 : ℝ) 1).domRestrict (δ j) ''
            ((Icc (0 : ℝ) 1).domRestrict (δ j) ⁻¹' (γ k '' Ioc 0 (ε k))) =
            γ k '' Ioc 0 (ε k) := by
          rw [image_preimage_eq_iff]
          intro x hx
          obtain ⟨s, hs, rfl⟩ := (hk ▸ hσ k) hx
          exact ⟨⟨s, hs⟩, rfl⟩
        rwa [this]
      have : P k = Subtype.val ''
          ((Icc (0 : ℝ) 1).domRestrict (δ j) ⁻¹' (γ k '' Ioc 0 (ε k))) := by
        ext s
        constructor
        · rintro ⟨hs, hs'⟩
          exact ⟨⟨s, hs⟩, hs', rfl⟩
        · rintro ⟨⟨s', hs'⟩, h, rfl⟩
          exact ⟨hs', h⟩
      rw [this]
      exact hpre.image _ continuous_subtype_val.continuousOn
    have hPpos : ∀ k, ∀ s ∈ P k, 0 < s := by
      intro k s hs
      rcases hs.1.1.lt_or_eq with h | h
      · exact h
      · exfalso
        obtain ⟨t, ht, hts⟩ := hs.2
        rw [← h, (hδ j).1] at hts
        exact hγne k t ⟨ht.1, ht.2.trans (hεle k)⟩ hts
    -- both sets of parameters come arbitrarily close to `0`
    have hPacc : ∀ k, σ k = j → ∀ η : ℝ, 0 < η → ∃ p ∈ P k, p < η := by
      intro k hk η hη
      by_contra hcon
      push Not at hcon
      have hsub : γ k '' Ioc 0 (ε k) ⊆ δ j '' Icc (min η 1) 1 := by
        rw [← himg k hk]
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨s, ⟨(min_le_left _ _).trans (hcon s hs), hs.1.2⟩, rfl⟩
      have hsubIcc : Icc (min η 1) 1 ⊆ Icc (0 : ℝ) 1 := fun t ht =>
        ⟨(lt_min hη one_pos).le.trans ht.1, ht.2⟩
      have hKclosed : IsClosed (δ j '' Icc (min η 1) 1) :=
        (isCompact_Icc.image_of_continuousOn ((hδc j).mono hsubIcc)).isClosed
      have hvcl : v ∈ closure (γ k '' Ioc 0 (ε k)) := by
        have hcw : ContinuousWithinAt (γ k) (Ioc 0 (ε k)) 0 :=
          ((hγc k) 0 h0).mono fun t ht => ⟨ht.1.le, ht.2.trans (hεle k)⟩
        have h0cl : (0 : ℝ) ∈ closure (Ioc 0 (ε k)) := by
          rw [closure_Ioc (hεpos k).ne]
          exact ⟨le_rfl, (hεpos k).le⟩
        have := hcw.mem_closure_image h0cl
        rwa [(hγ k).1] at this
      have hvK : v ∈ δ j '' Icc (min η 1) 1 := hKclosed.closure_subset_iff.2 hsub hvcl
      obtain ⟨s, hs, hsv⟩ := hvK
      have := hδi j (hsubIcc hs) h0 (hsv.trans (hδ j).1.symm)
      have hpos : 0 < s := (lt_min hη one_pos).trans_le hs.1
      exact hpos.ne' this
    have hi' : σ i' = j := hii'.symm
    obtain ⟨p, hp, -⟩ := hPacc i rfl 1 one_pos
    obtain ⟨p', hp', hp'lt⟩ := hPacc i' hi' p (hPpos i p hp)
    obtain ⟨q, hq, hqlt⟩ := hPacc i rfl p' (hPpos i' p' hp')
    have hmem : p' ∈ P i := (hPpc i rfl).ordConnected.out hq hp ⟨hqlt.le, hp'lt.le⟩
    have hsub : ∀ k, Ioc 0 (ε k) ⊆ Icc (0 : ℝ) 1 := fun k t ht =>
      ⟨ht.1.le, ht.2.trans (hεle k)⟩
    have hx1 : δ j p' ∈ γ i '' Icc 0 1 := image_mono (hsub i) hmem.2
    have hx2 : δ j p' ∈ γ i' '' Icc 0 1 := image_mono (hsub i') hp'.2
    have hv : δ j p' ∈ γ i '' Icc 0 1 ∩ γ i' '' Icc 0 1 := ⟨hx1, hx2⟩
    rw [hγd i i' hne, mem_singleton_iff] at hv
    obtain ⟨t, ht, hts⟩ := hmem.2
    exact hγne i t ⟨ht.1, ht.2.trans (hεle i)⟩ (hts.trans hv)
  simpa using Fintype.card_le_of_injective σ hinj

/-- Two stars of the same set at the same point have the same number of arcs. -/
theorem HasStarAt.unique {Γ V : Set M} {v : M} {n m : ℕ} (hn : HasStarAt I Γ V v n)
    (hm : HasStarAt I Γ V v m) : n = m :=
  le_antisymm (hn.le hm) (hm.le hn)

end Manifold
