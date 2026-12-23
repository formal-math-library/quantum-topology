/-
Discs whose finite ends are on the torus.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Link

/-!
# Discs with their ends on the torus

A boundary arc of a disc on a link lies over the knot or over the point, as its ends do.  So a disc
with pure chords at its finite punctures has a pure chord at infinity, and no boundary point over
the point.

## Main results

* `KnotContact.LinkCoordinates.IsFramedDisc.fst_ne`
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.LinkCoordinates

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type*} {u : ℂ → Phase}
  {x : ι → ℝ} {e : ι → S.FramedChord} {c : S.FramedChord}

/-- A connected part of the boundary over the point `p` has its limits over `p`. -/
theorem IsFramedDisc.fst_eq_of_tendsto (h : S.IsFramedDisc u x e c) {I : Set ℝ}
    (hI : IsPreconnected I) (hx : ∀ t ∈ I, ∀ i, t ≠ x i) {t : ℝ} (ht : t ∈ I) (h0 : (u t).1 = p)
    {l : Filter ℝ} [l.NeBot] (hl : I ∈ l) {y : Phase}
    (hy : Tendsto (fun t : ℝ => unitCovector (u t)) l (𝓝 y)) : y.1 = p := by
  have hc : ContinuousOn (fun t : ℝ => (u t).1) I :=
    continuous_fst.comp_continuousOn (h.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun t ht => ⟨by simp [upperHalf], fun i hi => hx t ht i (Complex.ofReal_injective hi)⟩)
  have h1 := isPreconnected_iff_subset_of_disjoint_closed.1 (hI.image _ hc) (range (K 0)) {p}
    ((K.periodic 0).compact_of_continuous (by positivity) (K.contDiff 0).continuous).isClosed
    isClosed_singleton (by
      rintro _ ⟨t, ht, rfl⟩
      exact (h.boundary t (hx t ht)).imp (fun h => h.2.imp fun s hs => hs.1) And.left) (by
      refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨-, ⟨s, rfl⟩, h⟩
      exact S.ne s h)
  have h2 := h1.resolve_left fun h1 => (h1 (mem_image_of_mem _ ht)).elim fun s hs =>
    S.ne s (hs.trans h0)
  exact isClosed_singleton.mem_of_tendsto ((continuous_fst.tendsto y).comp hy)
    (mem_of_superset hl fun t ht => h2 (mem_image_of_mem _ ht))

variable [Finite ι]

/-- **The boundary of a disc with its finite ends on the torus is over the knot.** -/
theorem IsFramedDisc.fst_ne (h : S.IsFramedDisc u x e c)
    (he : ∀ i, ((e i).curve 0).1 ≠ p ∧ ((e i).curve Real.pi).1 ≠ p)
    (hc : (c.curve 0).1 = p → (c.curve Real.pi).1 ≠ p) {t : ℝ} (ht : ∀ i, t ≠ x i) :
    (u t).1 ≠ p := by
  intro h0
  by_cases h1 : {i | t < x i}.Nonempty
  · obtain ⟨i, hi, hmin⟩ := exists_min_image _ x (toFinite _) h1
    exact (he i).2 (h.fst_eq_of_tendsto isPreconnected_Ico (fun s hs j hj =>
      (hmin j ((hs.1.trans_eq hj).lt_of_ne (ht j))).not_gt (hj ▸ hs.2)) (left_mem_Ico.2 hi) h0
        (Ico_mem_nhdsLT hi) (h.tendsto_left_right i).1)
  by_cases h2 : {i | x i < t}.Nonempty
  · obtain ⟨i, hi, hmax⟩ := exists_max_image _ x (toFinite _) h2
    exact (he i).1 (h.fst_eq_of_tendsto isPreconnected_Ioc (fun s hs j hj =>
      (hmax j ((hj.symm.trans_le hs.2).lt_of_ne (ht j).symm)).not_gt (hj ▸ hs.1))
        (right_mem_Ioc.2 hi) h0 (Ioc_mem_nhdsGT hi) (h.tendsto_left_right i).2)
  have hx : ∀ s ∈ univ, ∀ i, s ≠ x i := fun _ _ i =>
    (ht i).lt_or_gt.elim (fun h => absurd ⟨i, h⟩ h1) fun h => absurd ⟨i, h⟩ h2
  exact hc (h.fst_eq_of_tendsto isPreconnected_univ hx (mem_univ t) h0 univ_mem
    h.tendsto_atBot_atTop.2) (h.fst_eq_of_tendsto isPreconnected_univ hx (mem_univ t) h0 univ_mem
      h.tendsto_atBot_atTop.1)

/-- The end at infinity is then on the torus, too. -/
theorem IsFramedDisc.fst_curve_ne (h : S.IsFramedDisc u x e c)
    (he : ∀ i, ((e i).curve 0).1 ≠ p ∧ ((e i).curve Real.pi).1 ≠ p)
    (hc : (c.curve 0).1 = p → (c.curve Real.pi).1 ≠ p) :
    (c.curve 0).1 ≠ p ∧ (c.curve Real.pi).1 ≠ p := by
  have hK : IsClosed (range (K 0)) := ((K.periodic 0).compact_of_continuous (by positivity)
    (K.contDiff 0).continuous).isClosed
  have key {l : Filter ℝ} [l.NeBot] (hl : ∀ i, ∀ᶠ t in l, t ≠ x i) {y : Phase}
      (hy : Tendsto (fun t : ℝ => unitCovector (u t)) l (𝓝 y)) : y.1 ≠ p := by
    obtain ⟨s, hs⟩ : y.1 ∈ range (K 0) := by
      refine hK.mem_of_tendsto ((continuous_fst.tendsto y).comp hy) ?_
      filter_upwards [eventually_all.2 hl] with t ht
      obtain ⟨-, s, hs, -⟩ := (h.boundary t ht).resolve_right fun h1 => h.fst_ne he hc ht h1.1
      exact ⟨s, hs⟩
    exact hs ▸ S.ne s
  exact ⟨key (fun i => eventually_ne_atTop _) h.tendsto_atBot_atTop.2,
    key (fun i => eventually_ne_atBot _) h.tendsto_atBot_atTop.1⟩

end KnotContact.LinkCoordinates

end
