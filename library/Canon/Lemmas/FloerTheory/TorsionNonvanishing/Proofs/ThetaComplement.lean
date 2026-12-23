/-
The complement of the circles of a winding and the dual circle of a wound one.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FamilyComplement
import Canon.Lemmas.FloerAnalysis.ISO.BandLens

/-!
# The circles of a winding with a dual circle

A circle at a fixed height of the dual band of a wound index crosses the wound circle once and
misses the other circles of the winding.  A parallel of the wound circle joins its two sides, so
the circles of the winding and this circle together do not disconnect the surface.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate.isPreconnected_family_union_dual`:
  the complement is connected.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  {F : WindFrame X d k} {A : Finset (Fin k)} {n : ℤ} {h : Fin d → ℝ → ℝ}
  (hh : F.IsSmallTranslate n h) {j : Fin k}

include hh

/-- **The circles of a winding and a circle across a wound one do not disconnect the surface.** -/
theorem isPreconnected_family_union_dual (hj : j ∈ A) {r : ℝ} (hr : |r| < 39 / 40) :
    IsPreconnected (circleSet (F.family A n h) ∪ range fun s => F.dual j (s, r))ᶜ := by
  have := F.isOfType.compactSpace
  have := F.isOfType.t2Space
  have hD := F.isBand_dual j
  have hG := F.isBand_windBand A n (F.idx j)
  set w := F.windAngle n h j
  set μ : Set X := range fun s => F.dual j (s, r)
  set A₀ : Set X := circleSet (F.family A n h)
  set Y : Set X := (A₀ ∪ μ)ᶜ
  have hA₀ : IsClosed A₀ := isClosed_iUnion_of_finite fun l => (isCompact_range
    (F.isSmoothEmbedding_family A n (hh.contDiff l) (hh.periodic l)
      (hh.abs_lt l)).isEmbedding.continuous).isClosed
  have hper : Periodic (fun s => F.dual j (s, r)) (2 * π) := fun s => hD.periodic s r
  have hμc : IsClosed μ := (hper.compact_of_continuous Real.two_pi_pos.ne'
    (hD.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))).isClosed
  have hb : ∀ {t : ℝ}, |t| < 39 / 40 → |t| < 1 := fun ht => ht.trans (by norm_num)
  -- the circles in the dual band
  have hdual : ∀ p : ℝ × ℝ, |p.2| < 39 / 40 →
      (F.dual j p ∈ A₀ ↔ ∃ l : ℤ, p.1 = w p.2 + l * (2 * π)) := fun p hp => by
    rw [← hh.dual_mem_family_iff hj hp]
    refine ⟨fun hm => ?_, fun hm => mem_iUnion.2 ⟨_, hm⟩⟩
    obtain ⟨l, u, hu⟩ := mem_iUnion.1 hm
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [F.family_exp A n (hh.periodic l)] at hu
    obtain rfl := F.eq_idx_of_windBand_eq_dual (hh.abs_lt l s) (hb hp) hu
    exact ⟨Circle.exp s, (F.family_exp A n (hh.periodic _) s).trans hu⟩
  have hμ : ∀ p : ℝ × ℝ, |p.2| < 1 → F.dual j p ∈ μ → p.2 = r := by
    rintro p hp ⟨s, hs⟩
    exact (hD.injective (s, r) p (hb hr) hp hs).1.symm
  -- the two sides of the dual circle, cut along the wound circle
  set I : Bool → Set ℝ := fun σ => if σ then Ioo r (39 / 40) else Ioo (-39 / 40) r
  have hI : ∀ σ, ∀ t ∈ I σ, |t| < 39 / 40 ∧ t ≠ r := fun σ t ht => by
    obtain ⟨h1, h2⟩ := _root_.abs_lt.1 hr
    cases σ <;> simp only [I, Bool.false_eq_true, if_false, if_true, mem_Ioo] at ht
    exacts [⟨_root_.abs_lt.2 ⟨by linarith, by linarith⟩, ht.2.ne⟩,
      ⟨_root_.abs_lt.2 ⟨by linarith, by linarith⟩, ht.1.ne'⟩]
  have hIo : ∀ σ, IsOpen (I σ) := fun σ => by cases σ <;> exact isOpen_Ioo
  set P : Bool → Set X := fun σ =>
    (fun q : ℝ × ℝ => F.dual j (w q.2 + q.1, q.2)) '' (Ioo 0 (2 * π) ×ˢ I σ)
  have hPY : ∀ σ, P σ ⊆ Y := by
    rintro σ _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ (hm | hm)
    · obtain ⟨l, hl⟩ := (hdual (w t + x, t) (hI σ t ht).1).1 hm
      simp only [add_right_inj] at hl
      have hl0 : (0 : ℝ) < l := by nlinarith [hx.1, Real.two_pi_pos]
      have hl1 : (l : ℝ) < 1 := by nlinarith [hx.2, Real.two_pi_pos]
      norm_cast at hl0 hl1
      omega
    · exact (hI σ t ht).2 (hμ (w t + x, t) (hb (hI σ t ht).1) hm)
  have hPc : ∀ σ, IsPreconnected (P σ) := fun σ => (isPreconnected_Ioo.prod (by
    cases σ <;> exact isPreconnected_Ioo)).image _ <| by
      refine hD.contMDiff.continuous.comp_continuousOn
        ((ContinuousOn.add ?_ continuousOn_fst).prodMk continuousOn_snd)
      exact (ContinuousOn.comp (fun t ht => (hh.differentiableAt_windAngle
        (hI σ t ht).1).continuousAt.continuousWithinAt) continuousOn_snd fun q hq => hq.2)
  have hmemP : ∀ σ (p : ℝ × ℝ), p.2 ∈ I σ → F.dual j p ∉ A₀ → F.dual j p ∈ P σ := by
    intro σ p hp hA
    obtain ⟨m, hm⟩ := exists_add_mem_Ico (p.1 - w p.2)
    refine ⟨(p.1 - w p.2 + m * (2 * π), p.2), ⟨⟨lt_of_le_of_ne hm.1 fun e => hA ?_, hm.2⟩, hp⟩, ?_⟩
    · exact (hdual p (hI σ _ hp).1).2 ⟨-m, by push_cast; linarith⟩
    · simp only [← add_assoc, add_sub_cancel]
      exact hD.periodic_int m p.1 p.2
  -- angles of the wound circle at three heights
  set g := h (F.idx j)
  have hexp : ∀ s, F.family A n h (F.idx j) (Circle.exp s) = F.windBand A n (F.idx j) (s, g s) :=
    F.family_exp A n (hh.periodic _)
  have hpt : ∀ {t : ℝ}, |t| < 39 / 40 →
      ∃ a, F.windBand A n (F.idx j) (a, g a) = F.dual j (w t, t) := fun {t} ht => by
    obtain ⟨u, hu⟩ := (hh.dual_mem_family_iff hj (p := (w t, t)) ht).2 ⟨0, by simp [w]⟩
    obtain ⟨a, rfl⟩ := Circle.exp_surjective u
    exact ⟨a, (hexp a).symm.trans hu⟩
  obtain ⟨a₀, ha₀⟩ := hpt hr
  have hcross : ∀ s, F.windBand A n (F.idx j) (s, g s) ∈ μ →
      ∃ l : ℤ, s = a₀ + l * (2 * π) := by
    rintro s ⟨v, hv⟩
    obtain ⟨l, hl⟩ := (hh.dual_mem_family_iff hj (p := (v, r)) hr).1
      ⟨_, (hexp s).trans hv.symm⟩
    have e : F.family A n h (F.idx j) (Circle.exp s) =
        F.family A n h (F.idx j) (Circle.exp a₀) := by
      rw [hexp, hexp, ha₀, ← hv]
      simp only [show v = w r + l * (2 * π) from hl, hD.periodic_int]
    exact Circle.exp_eq_exp.1 ((hh.isCurveFamily A).injective _ e)
  have hend : ∀ σ, ∃ a ∈ Ioo a₀ (a₀ + 2 * π), ∃ t ∈ I σ,
      F.windBand A n (F.idx j) (a, g a) = F.dual j (w t, t) := fun σ => by
    obtain ⟨t, ht⟩ : (I σ).Nonempty := by
      obtain ⟨h1, h2⟩ := _root_.abs_lt.1 hr
      cases σ <;> simp only [I, Bool.false_eq_true, if_false, if_true, nonempty_Ioo] <;> linarith
    obtain ⟨a, ha⟩ := hpt (hI σ t ht).1
    obtain ⟨m, hm⟩ := exists_add_mem_Ico (a - a₀)
    have hpair : (a + m * (2 * π), g (a + m * (2 * π))) = (a + m * (2 * π), g a) := by
      simp only [g, (hh.periodic (F.idx j)).int_mul m a]
    refine ⟨a + m * (2 * π), ⟨lt_of_le_of_ne (by linarith [hm.1]) fun e => (hI σ t ht).2 ?_,
      by linarith [hm.2]⟩, t, ht, ?_⟩
    · have : F.windBand A n (F.idx j) (a, g a) = F.dual j (w r, r) := by
        rw [← ha₀, e, hpair, hG.periodic_int]
      exact (hD.injective (w t, t) (w r, r) (hb (hI σ t ht).1) (hb hr) (ha.symm.trans this)).1
    · rw [hpair, hG.periodic_int, ha]
  choose a haI t ht hat using hend
  set J : Set ℝ := uIcc (a true) (a false)
  have hJ : J ⊆ Ioo a₀ (a₀ + 2 * π) := ordConnected_Ioo.uIcc_subset (haI true) (haI false)
  -- a parallel of the wound circle between the two sides
  have hcont : Continuous fun q : ℝ × ℝ => F.windBand A n (F.idx j) (q.2, g q.2 + q.1) :=
    hG.contMDiff.continuous.comp (continuous_snd.prodMk
      (((hh.contDiff _).continuous.comp continuous_snd).add continuous_fst))
  have hJμ : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ s ∈ J,
      |g s + τ| < 1 ∧ F.windBand A n (F.idx j) (s, g s + τ) ∉ μ := by
    refine (isCompact_uIcc : IsCompact J).eventually_forall_of_forall_eventually fun s hs => ?_
    refine (isOpen_lt (((hh.contDiff _).continuous.comp continuous_snd).add continuous_fst).abs
      continuous_const |>.inter (hμc.isOpen_compl.preimage hcont)).mem_nhds
      ⟨by simpa using hh.abs_lt _ s, ?_⟩
    simp only [mem_preimage, mem_compl_iff, add_zero]
    intro hm
    obtain ⟨l, hl⟩ := hcross s hm
    have hl0 : (0 : ℝ) < l := by nlinarith [(hJ hs).1, Real.two_pi_pos]
    have hl1 : (l : ℝ) < 1 := by nlinarith [(hJ hs).2, Real.two_pi_pos]
    norm_cast at hl0 hl1
    omega
  have hJend : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ σ,
      F.windBand A n (F.idx j) (a σ, g (a σ) + τ) ∈ F.dual j '' (univ ×ˢ I σ) := by
    refine eventually_all.2 fun σ => ?_
    refine ((hcont.comp (continuous_id.prodMk continuous_const)).continuousAt
      (x := (0 : ℝ))).preimage_mem_nhds ((hD.isOpen_image (isOpen_univ.prod (hIo σ)) fun p hp =>
        hb (hI σ _ hp.2).1).mem_nhds ⟨(w (t σ), t σ), ⟨trivial, ht σ⟩, ?_⟩)
    simp [hat]
  obtain ⟨τ, ⟨hτJ, hτend⟩, hτ0⟩ := (((hJμ.and hJend).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {(0 : ℝ)}ᶜ))).exists
  set C : Set X := (fun s => F.windBand A n (F.idx j) (s, g s + τ)) '' J
  have hCA : ∀ s ∈ J, F.windBand A n (F.idx j) (s, g s + τ) ∉ A₀ := by
    intro s hs hm
    obtain ⟨l, u, hu⟩ := mem_iUnion.1 hm
    obtain ⟨v, rfl⟩ := Circle.exp_surjective u
    rw [F.family_exp A n (hh.periodic l)] at hu
    obtain rfl := F.windBand_disjoint A n (p := (v, h l v)) (hh.abs_lt l v) (hτJ s hs).1 hu
    obtain ⟨h2, m, hm'⟩ := hG.injective (v, g v) (s, g s + τ) (hh.abs_lt _ v) (hτJ s hs).1 hu
    simp only at h2 hm'
    rw [show v = s + m * (2 * π) by linarith] at h2
    simp only [g, (hh.periodic (F.idx j)).int_mul m s] at h2
    exact hτ0 (by simpa using h2)
  have hCY : C ⊆ Y := by
    rintro _ ⟨s, hs, rfl⟩
    exact fun hm => hm.elim (hCA s hs) (hτJ s hs).2
  have hCP : ∀ σ, (C ∩ P σ).Nonempty := fun σ => by
    obtain ⟨p, ⟨-, hp⟩, hpe⟩ := hτend σ
    have haJ : a σ ∈ J := by cases σ <;> simp [J]
    exact ⟨_, mem_image_of_mem _ haJ, hpe ▸ hmemP σ p hp (hpe.symm ▸ hCA _ haJ)⟩
  -- the component of the two sides is everything
  have hYo : IsOpen Y := (hA₀.union hμc).isOpen_compl
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  obtain ⟨y₀, hy₀C, hy₀⟩ := hCP true
  set U := connectedComponentIn Y y₀
  have hPU : ∀ σ, P σ ⊆ U := fun σ => by
    obtain ⟨y, hyC, hy⟩ := hCP σ
    have hy' : y ∈ U := (isPreconnected_uIcc.image _ (hcont.comp
      (continuous_const.prodMk continuous_id)).continuousOn).subset_connectedComponentIn
        hy₀C hCY hyC
    rw [show U = connectedComponentIn Y y from connectedComponentIn_eq hy']
    exact (hPc σ).subset_connectedComponentIn hy (hPY σ)
  set V : Set X := F.dual j '' {p | |p.2| < 39 / 40} ∩ A₀ᶜ
  have hVo : IsOpen V := (hD.isOpen_image (isOpen_lt continuous_snd.abs continuous_const)
    fun p hp => hb hp).inter hA₀.isOpen_compl
  have hVU : V ⊆ U ∪ μ := by
    rintro _ ⟨⟨p, hp, rfl⟩, hpA⟩
    obtain ⟨h1, h2⟩ := _root_.abs_lt.1 (show |p.2| < 39 / 40 from hp)
    rcases lt_trichotomy p.2 r with hlt | heq | hgt
    · exact Or.inl (hPU false (hmemP false p ⟨by linarith, hlt⟩ hpA))
    · exact Or.inr ⟨p.1, by simp [← heq]⟩
    · exact Or.inl (hPU true (hmemP true p ⟨hgt, h2⟩ hpA))
  suffices hYU : Y ⊆ U by
    rw [Subset.antisymm hYU (connectedComponentIn_subset Y y₀)]
    exact isPreconnected_connectedComponentIn
  intro x hx
  by_contra hxU
  set O : Set X := ⋃ y ∈ Y \ U, connectedComponentIn Y y
  have hOo : IsOpen O := isOpen_biUnion fun y _ => hYo.connectedComponentIn
  have hO : ∀ z ∈ O, z ∉ U ∧ z ∉ μ := fun z hz => by
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hz
    exact ⟨fun hzU => hy.2 (by
      rw [show U = connectedComponentIn Y y from
        (connectedComponentIn_eq hzU).trans (connectedComponentIn_eq hzy).symm]
      exact mem_connectedComponentIn hy.1),
      fun hzμ => connectedComponentIn_subset Y y hzy (Or.inr hzμ)⟩
  have hcover : A₀ᶜ ⊆ (U ∪ V) ∪ O := by
    intro z hz
    by_cases hzμ : z ∈ μ
    · obtain ⟨s, rfl⟩ := hzμ
      exact Or.inl (Or.inr ⟨⟨(s, r), hr, rfl⟩, hz⟩)
    · have hzY : z ∈ Y := fun hm => hm.elim hz hzμ
      by_cases hzU : z ∈ U
      exacts [Or.inl (Or.inl hzU),
        Or.inr (mem_iUnion₂.2 ⟨z, ⟨hzY, hzU⟩, mem_connectedComponentIn hzY⟩)]
  obtain ⟨z, -, hz1, hz2⟩ := F.isPreconnected_family A n (fun l => (hh.contDiff l).continuous)
    hh.periodic hh.abs_lt (U ∪ V) O (hYo.connectedComponentIn.union hVo) hOo hcover
    ⟨y₀, fun hm => hPY true hy₀ (Or.inl hm), Or.inl (mem_connectedComponentIn (hPY true hy₀))⟩
    ⟨x, fun hm => hx (Or.inl hm),
      mem_iUnion₂.2 ⟨x, ⟨hx, hxU⟩, mem_connectedComponentIn hx⟩⟩
  exact hz1.elim (hO z hz2).1 fun hzV => (hVU hzV).elim (hO z hz2).1 (hO z hz2).2

end FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate

end
