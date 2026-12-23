import Canon.Lemmas.Geometry.Manifold.SmoothArc.Local
import Canon.Lemmas.Geometry.Manifold.SmoothArc.Regular

/-!
# The star at a common end of edges

A set made of finitely many regular edges which meet only at their ends has a star at each of these
ends, with one arc for each end of an edge there.

## Main results

* `Manifold.isSmoothArcOn_of_edge`: a piece of an edge which does not hold both ends is a smooth
  embedded arc.
* `Manifold.hasStarAt_card_ends`: the star.
-/

open Set Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace Manifold

/-- The parameter of an edge at distance `t / 3` from its start, or from its end when `b` is
true. -/
noncomputable def edgeEndParam (b : Bool) (t : ℝ) : ℝ :=
  if b then -(1 / 3) * t + 1 else 1 / 3 * t + 0

/-- For `0 < t ≤ 1` the parameter is an inner parameter of the edge. -/
theorem edgeEndParam_mem_Ioo (b : Bool) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    edgeEndParam b t ∈ Ioo (0 : ℝ) 1 := by
  cases b
  · exact ⟨by simp only [edgeEndParam]; norm_num; linarith [ht.1], by
      simp only [edgeEndParam]; norm_num; linarith [ht.2]⟩
  · exact ⟨by simp only [edgeEndParam]; norm_num; linarith [ht.2], by
      simp only [edgeEndParam]; norm_num; linarith [ht.1]⟩

/-- At `t = 0` the parameter is the start or the end of the edge. -/
theorem edgeEndParam_zero (b : Bool) : edgeEndParam b 0 = if b then 1 else 0 := by
  cases b <;> simp [edgeEndParam]

/-- If a regular edge takes its value at an inner parameter at no other parameter, each piece of it
which does not hold both ends is a smooth embedded arc. -/
theorem isSmoothArcOn_of_edge [T2Space M] {e : ℝ → M}
    (he : ∀ t ∈ Icc (0 : ℝ) 1, IsRegularCurveAt I e (Icc 0 1) t)
    (hinj : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, e s = e t → s = t) {a b : ℝ} (hab : a < b)
    (ha : 0 ≤ a) (hb : b ≤ 1) (h : 0 < a ∨ b < 1) : IsSmoothArcOn I e (Icc a b) := by
  refine isSmoothArcOn_Icc_of_injOn (J := Icc 0 1) (fun t ht => (he t ht).1)
    (fun t ht => (he t ht).2) hab (Icc_subset_Icc ha hb) fun s hs t ht hst => ?_
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hs.1, hs.2.trans hb⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ha.trans ht.1, ht.2.trans hb⟩
  by_contra hne
  have h1 : ∀ r ∈ Icc a b, r ∈ Icc (0 : ℝ) 1 → r ∉ Ioo (0 : ℝ) 1 → r = if 0 < a then 1 else 0 := by
    intro r hr hrI hr'
    rcases eq_or_lt_of_le hrI.1 with h0 | h0
    · rw [← h0, if_neg (not_lt.2 (h0 ▸ hr.1))]
    · have : r = 1 := le_antisymm hrI.2 (not_lt.1 fun h1 => hr' ⟨h0, h1⟩)
      rcases h with h | h
      · rw [this, if_pos h]
      · linarith [hr.2]
  exact hne ((h1 s hs hsI fun h => hne (hinj s h t htI hst)).trans
    (h1 t ht htI fun h => hne (hinj t h s hsI hst.symm).symm).symm)

/-- Let `S` consist, apart from a closed set which misses the point `v`, of finitely many regular
edges which meet at most at their ends. Then `S` has a star at `v`, with one arc for each end of
an edge at `v`. -/
theorem hasStarAt_card_ends [T2Space M] {ι : Type*} [Finite ι] {e : ι → ℝ → M} {S V K : Set M}
    {v : M} (he : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, IsRegularCurveAt I (e i) (Icc 0 1) t)
    (hinj : ∀ i j, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, e i s = e j t → i = j ∧ s = t)
    (hv : ∀ i, v ∉ e i '' Ioo 0 1) (hK : IsClosed K) (hvK : v ∉ K)
    (hcov : S ⊆ insert v (K ∪ ⋃ i, e i '' Icc 0 1)) (hsub : ∀ i, e i '' Ioo 0 1 ⊆ S \ V) :
    HasStarAt I S V v (Nat.card {p : ι × Bool // e p.1 (if p.2 then 1 else 0) = v}) := by
  classical
  have hc : ∀ i, ContinuousOn (e i) (Icc 0 1) := fun i t ht => (he i t ht).1.continuousWithinAt
  have hcpt : ∀ i {a b : ℝ}, 0 ≤ a → b ≤ 1 → IsClosed (e i '' Icc a b) := fun i a b ha hb =>
    (isCompact_Icc.image_of_continuousOn ((hc i).mono (Icc_subset_Icc ha hb))).isClosed
  let σ : Fin (Nat.card {p : ι × Bool // e p.1 (if p.2 then 1 else 0) = v}) ≃
      {p : ι × Bool // e p.1 (if p.2 then 1 else 0) = v} := (Finite.equivFin _).symm
  -- the arc along an end of an edge
  let arc : ι × Bool → ℝ → M := fun p t => e p.1 (edgeEndParam p.2 t)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have harc0 : ∀ p, arc p 0 = e p.1 (if p.2 then 1 else 0) := fun p => by
    simp only [arc, edgeEndParam_zero]
  have hpiece : ∀ i {a b : ℝ}, a < b → 0 ≤ a → b ≤ 1 → (0 < a ∨ b < 1) →
      IsSmoothArcOn I (e i) (Icc a b) := fun i =>
    isSmoothArcOn_of_edge (he i) fun s hs t ht h => (hinj i i s hs t ht h).2
  have harc : ∀ p, IsSmoothArcOn I (arc p) (Icc 0 1) := by
    rintro ⟨i, b⟩
    cases b
    · exact (hpiece i (a := 0) (b := 1 / 3) (by norm_num) le_rfl (by norm_num)
        (Or.inr (by norm_num))).comp_affine (a := 1 / 3) (b := 0) (by norm_num)
        (uniqueDiffOn_Icc zero_lt_one) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · exact (hpiece i (a := 2 / 3) (b := 1) (by norm_num) (by norm_num) le_rfl
        (Or.inl (by norm_num))).comp_affine (a := -(1 / 3)) (b := 1) (by norm_num)
        (uniqueDiffOn_Icc zero_lt_one) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun k => arc (σ k).1, fun k => ⟨(harc0 _).trans (σ k).2, harc _⟩, fun k l hkl => ?_, ?_,
    ?_⟩
  · refine Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨⟨0, h01, (harc0 _).trans (σ k).2⟩, ⟨0, h01, (harc0 _).trans (σ l).2⟩⟩)
    rintro x ⟨⟨t, ht, rfl⟩, t', ht', h⟩
    have hkl' : (σ k).1 ≠ (σ l).1 := fun h => hkl (σ.injective (Subtype.ext h))
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0]
      exact (harc0 _).trans (σ k).2
    rcases eq_or_lt_of_le ht'.1 with h0' | h0'
    · rw [← h, ← h0']
      exact (harc0 _).trans (σ l).2
    · exfalso
      have h2 := edgeEndParam_mem_Ioo (σ l).1.2 ⟨h0', ht'.2⟩
      obtain ⟨h3, h4⟩ := hinj _ _ _ (edgeEndParam_mem_Ioo (σ k).1.2 ⟨h0, ht.2⟩) _
        ⟨h2.1.le, h2.2.le⟩ h.symm
      refine hkl' (Prod.ext h3 ?_)
      by_contra hb
      rcases hbk : (σ k).1.2 <;> rcases hbl : (σ l).1.2 <;> rw [hbk, hbl] at h4 hb
      · exact hb rfl
      · simp only [edgeEndParam] at h4
        norm_num at h4
        linarith [ht.2, ht'.2]
      · simp only [edgeEndParam] at h4
        norm_num at h4
        linarith [ht.2, ht'.2]
      · exact hb rfl
  · rw [mem_nhdsWithin]
    refine ⟨(K ∪ ⋃ i, e i '' Icc (if e i 0 = v then 1 / 3 else 0)
      (if e i 1 = v then 2 / 3 else 1))ᶜ, ?_, ?_, ?_⟩
    · refine isOpen_compl_iff.2 (hK.union (isClosed_iUnion_of_finite fun i => hcpt i ?_ ?_))
      · split_ifs <;> norm_num
      · split_ifs <;> norm_num
    · rintro (hm | hm)
      · exact hvK hm
      · obtain ⟨i, t, ht, h⟩ := mem_iUnion.1 hm
        have ht0 : (0 : ℝ) ≤ t := le_trans (by split_ifs <;> norm_num) ht.1
        have ht1 : t ≤ 1 := le_trans ht.2 (by split_ifs <;> norm_num)
        rcases eq_or_lt_of_le ht0 with h0 | h0
        · rw [← h0] at h ht
          rw [if_pos h] at ht
          norm_num at ht
        rcases eq_or_lt_of_le ht1 with h1 | h1
        · rw [h1] at h ht
          rw [if_pos h] at ht
          norm_num at ht
        · exact hv i ⟨t, ⟨h0, h1⟩, h⟩
    · rintro x ⟨hxK, hx⟩
      simp only [mem_compl_iff, mem_union, not_or] at hxK
      rcases hcov hx with rfl | hxK' | hxE
      · exact mem_insert _ _
      · exact absurd hxK' hxK.1
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hxE
        refine mem_insert_of_mem _ ?_
        have hnot : ¬ (t ∈ Icc (if e i 0 = v then (1 / 3 : ℝ) else 0)
            (if e i 1 = v then 2 / 3 else 1)) := fun hmem =>
          hxK.2 (mem_iUnion.2 ⟨i, t, hmem, rfl⟩)
        rw [mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with hlt | hlt
        · have hi : e i 0 = v := by
            by_contra hi
            rw [if_neg hi] at hlt
            linarith [ht.1]
          rw [if_pos hi] at hlt
          refine mem_iUnion.2 ⟨σ.symm ⟨(i, false), hi⟩, 3 * t,
            ⟨by linarith [ht.1], by linarith⟩, ?_⟩
          simp only [σ.apply_symm_apply, arc, edgeEndParam]
          norm_num
          congr 1
          ring
        · have hi : e i 1 = v := by
            by_contra hi
            rw [if_neg hi] at hlt
            linarith [ht.2]
          rw [if_pos hi] at hlt
          refine mem_iUnion.2 ⟨σ.symm ⟨(i, true), hi⟩, 3 * (1 - t),
            ⟨by linarith [ht.2], by linarith⟩, ?_⟩
          simp only [σ.apply_symm_apply, arc, edgeEndParam]
          norm_num
          congr 1
          ring
  · rintro x ⟨hx, hxv⟩
    obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hx
    have ht0 : 0 < t := by
      refine lt_of_le_of_ne ht.1 ?_
      rintro rfl
      exact hxv ((harc0 _).trans (σ k).2)
    exact hsub _ (mem_image_of_mem _ (edgeEndParam_mem_Ioo _ ⟨ht0, ht.2⟩))

end Manifold
