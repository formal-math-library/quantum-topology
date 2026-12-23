/-
The fill lemma with a thick edge: what a curve bounds by small balls and by a closed part of the
curves lies near them.
-/
import Canon.Lemmas.BorderedFloer.DomainFiniteness
import Canon.Lemmas.RiemannSurface.Trap

/-!
# The fill lemma with a thick edge

A twist moves the values of a curve near a closed part `F` of the curves, so there the edge of its
image is known only to be near `F`.  The fill lemma holds all the same: the complement of the curves
stays connected without `F`, and the ray of the basepoint is never covered.  So an open image whose
edge goes into one family of curves, near `F` and into `g` small balls lies near `F` and the balls,
with one radius for all choices of the centres.

## Main results

* `BorderedFloer.Isotopy.exists_trap_mem_nhdsSet`: the trap about a closed set.
* `BorderedFloer.Isotopy.exists_thick_fill_radius`: the fill lemma.
-/

open scoped Topology
open Set Filter HeegaardFloer Metric

noncomputable section

namespace BorderedFloer.Isotopy

section Trap

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace ℂ S]
  {A C D : Set S} {b : S}

/-- Outside a neighbourhood of a closed set `D` all points off `C` are joined to the point `b` by
preconnected sets off `A` that avoid one neighbourhood of `D`, if the complement of `A` and `D` is
connected and that of `C` is locally finitely connected. -/
theorem exists_joining_mem_nhdsSet (hA : IsClosed A) (hD : IsClosed D)
    (hAD : IsPreconnected (Aᶜ \ D)) (hAC : A ⊆ C)
    (hloc : ∀ p : S, ∀ W ∈ 𝓝 p, ∃ U ∈ 𝓝 p, ∃ P : Set (Set S), P.Finite ∧
      (∀ s ∈ P, IsPreconnected s ∧ s ⊆ W \ C) ∧ U \ C ⊆ ⋃₀ P)
    (hb : b ∈ Aᶜ \ D) {W : Set S} (hW : W ∈ 𝓝ˢ D) :
    ∃ W' ∈ 𝓝ˢ D, ∀ s ∉ C ∪ W, ∃ G : Set S, IsPreconnected G ∧ s ∈ G ∧ b ∈ G ∧
      Disjoint G (A ∪ W') := by
  have := ChartedSpace.locallyPathConnectedSpace ℂ S
  have hVp : IsPathConnected (Aᶜ \ D) :=
    (hA.isOpen_compl.sdiff hD).isConnected_iff_isPathConnected.1 ⟨⟨b, hb⟩, hAD⟩
  -- around each other point finitely many pieces, each joined to the uncovered point
  have hstep : ∀ p : S, p ∉ D → ∃ U ∈ 𝓝 p, ∃ T : Set S, IsClosed T ∧ Disjoint T D ∧
      ∀ s ∈ U \ C, ∃ G ⊆ T \ A, IsPreconnected G ∧ s ∈ G ∧ b ∈ G := by
    intro p hp
    obtain ⟨K, hK, hKc, hKa⟩ := exists_mem_nhds_isClosed_subset (hD.isOpen_compl.mem_nhds hp)
    obtain ⟨U, hU, P, hPfin, hP, hcov⟩ := hloc p K hK
    have hpath : ∀ s : Set S, s ∈ P → s.Nonempty → ∃ R ⊆ Aᶜ \ D, IsCompact R ∧
        IsPreconnected R ∧ b ∈ R ∧ (s ∩ R).Nonempty := by
      intro s hs ⟨t, ht⟩
      obtain ⟨γ, hγ⟩ := hVp.joinedIn b hb t
        ⟨fun h => ((hP s hs).2 ht).2 (hAC h), fun h => hKa ((hP s hs).2 ht).1 h⟩
      exact ⟨range γ, range_subset_iff.2 hγ, isCompact_range γ.continuous,
        isPreconnected_range γ.continuous, ⟨0, γ.source⟩, t, ht, 1, γ.target⟩
    choose! R hRV hRc hRp hbR hsR using hpath
    refine ⟨U, hU, K ∪ ⋃ s ∈ {s ∈ P | s.Nonempty}, R s, hKc.union
      ((hPfin.subset (sep_subset _ _)).isClosed_biUnion fun s hs => (hRc s hs.1 hs.2).isClosed),
      disjoint_left.2 ?_, fun s hs => ?_⟩
    · rintro x (h | h) hxD
      · exact hKa h hxD
      · obtain ⟨s, hs, h⟩ := mem_iUnion₂.1 h
        exact (hRV s hs.1 hs.2 h).2 hxD
    · obtain ⟨Q, hQ, hsQ⟩ := hcov hs
      have hne : Q.Nonempty := ⟨s, hsQ⟩
      obtain ⟨t, htQ, htR⟩ := hsR Q hQ hne
      exact ⟨Q ∪ R Q, union_subset (fun x hx => ⟨.inl ((hP Q hQ).2 hx).1,
        fun h => ((hP Q hQ).2 hx).2 (hAC h)⟩) (fun x hx => ⟨.inr (mem_iUnion₂.2 ⟨Q, ⟨hQ, hne⟩, hx⟩),
        (hRV Q hQ hne hx).1⟩), (hP Q hQ).1.union t htQ htR (hRp Q hQ hne), .inl hsQ,
        .inr (hbR Q hQ hne)⟩
  choose! U hU T hTc hTa hG using hstep
  have hDW : D ⊆ interior W := subset_interior_iff_mem_nhdsSet.2 hW
  obtain ⟨ts, hts, hcover⟩ := (isOpen_interior (s := W)).isClosed_compl.isCompact.elim_nhds_subcover
    U fun p hp => hU p fun h => hp (hDW h)
  have hne : ∀ p ∈ ts, p ∉ D := fun p hp h => hts p hp (hDW h)
  refine ⟨(⋃ p ∈ ts, T p)ᶜ, (isClosed_biUnion_finset fun p hp =>
    hTc p (hne p hp)).isOpen_compl.mem_nhdsSet.2 fun a ha h => ?_, fun s hs => ?_⟩
  · obtain ⟨p, hp, h⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (hTa p (hne p hp)) h ha
  · obtain ⟨p, hp, hsU⟩ := mem_iUnion₂.1 (hcover (fun h => hs (.inr (interior_subset h)) :
      s ∈ (interior W)ᶜ))
    obtain ⟨G, hGT, hGc, hsG, hbG⟩ := hG p (hne p hp) s ⟨hsU, fun h => hs (.inl h)⟩
    exact ⟨G, hGc, hsG, hbG, disjoint_left.2 fun x hx hx' =>
      hx'.elim (hGT hx).2 fun h => h (mem_iUnion₂.2 ⟨p, hp, (hGT hx).1⟩)⟩

/-- **The trap about a closed set.** A neighbourhood `W'` of `D` so small that a closed set whose
inner points are off `A ∪ W'`, that misses `b` and has its points outside `C` dense, lies in the
closed neighbourhood `W` of `D`. -/
theorem exists_trap_mem_nhdsSet (hA : IsClosed A) (hD : IsClosed D)
    (hAD : IsPreconnected (Aᶜ \ D)) (hAC : A ⊆ C)
    (hloc : ∀ p : S, ∀ W ∈ 𝓝 p, ∃ U ∈ 𝓝 p, ∃ P : Set (Set S), P.Finite ∧
      (∀ s ∈ P, IsPreconnected s ∧ s ⊆ W \ C) ∧ U \ C ⊆ ⋃₀ P)
    (hb : b ∈ Aᶜ \ D) {W : Set S} (hW : W ∈ 𝓝ˢ D) (hWc : IsClosed W) :
    ∃ W' ∈ 𝓝ˢ D, ∀ K : Set S, IsClosed K → b ∉ K → K ⊆ closure (K \ C) →
      (∀ s ∈ K, s ∉ A ∪ W' → K ∈ 𝓝 s) → K ⊆ W := by
  obtain ⟨W', hW', hjoin⟩ := exists_joining_mem_nhdsSet hA hD hAD hAC hloc hb hW
  refine ⟨W', hW', fun K hK hKb hdense hopen =>
    hdense.trans (closure_minimal (fun s hs => ?_) hWc)⟩
  by_contra hsW
  obtain ⟨G, hG, hsG, hbG, hdisj⟩ := hjoin s fun h => h.elim hs.2 hsW
  refine hKb (interior_subset (hG.subset_left_of_subset_union isOpen_interior hK.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) (fun x hx => or_iff_not_imp_right.2 fun hxK =>
      mem_interior_iff_mem_nhds.2 (hopen x (not_not.1 hxK) (disjoint_left.1 hdisj hx)))
    ⟨s, hsG, mem_interior_iff_mem_nhds.2 (hopen s hs.1 (disjoint_left.1 hdisj hsG))⟩ hbG))

end Trap

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The ray of the basepoint has a point outside every finite set. -/
theorem exists_mem_baseRay_notMem (H : AnalyticBorderedDiagram Z) {T : Set H.Surface}
    (hT : T.Finite) : ∃ b ∈ H.baseRay, b ∉ T := by
  have hinj : InjOn (fun r : ℝ => H.endChart.symm (r : ℂ)) (Ioo (0 : ℝ) 1) := by
    have hmem : ∀ r ∈ Ioo (0 : ℝ) 1, (r : ℂ) ∈ H.endChart.target := fun r hr => by
      rw [H.endChart_spec.2.2.1, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact hr.2
    exact fun r hr s hs h => Complex.ofReal_injective
      (H.endChart.symm.injOn (hmem r hr) (hmem s hs) h)
  exact (((Ioo_infinite one_pos).image hinj).sdiff hT).nonempty

/-- **The fill lemma with a thick edge.** For a closed part `A` of the curves with connected
complement, a closed part `F` of `A` and a continuous injection `e` into a metric space there is for
each `ε` one radius `δ` such that a closed set which misses the ray of the basepoint, has its points
off the curves dense, and is a neighbourhood of each of its points off `A`, off the `δ`-balls about
`g` centres and at distance at least `δ` from `F`, lies within `ε` of the centres and of `F`. -/
theorem exists_thick_fill_radius (H : AnalyticBorderedDiagram Z) {A F : Set H.Surface}
    (hA : IsClosed A) (hAc : IsPreconnected Aᶜ) (hAC : A ⊆ H.alphaSet ∪ H.betaSet)
    (hF : IsClosed F) (hFA : F ⊆ A) {G : Type*} [MetricSpace G] {e : H.Surface → G}
    (he : Continuous e) (hinj : Function.Injective e) (g : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (c : Fin g → H.Surface) (K : Set H.Surface), IsClosed K → Disjoint K H.baseRay →
      K ⊆ closure (K \ (H.alphaSet ∪ H.betaSet)) →
      (∀ s ∈ K, s ∉ A → (∀ i, δ ≤ dist (e s) (e (c i))) → (∀ a ∈ F, δ ≤ dist (e s) (e a)) →
        K ∈ 𝓝 s) →
      ∀ s ∈ K, (∃ i, dist (e s) (e (c i)) ≤ ε) ∨ ∃ a ∈ F, dist (e s) (e a) ≤ ε := by
  have hstep : ∀ c : Fin g → H.Surface, ∃ r > 0, ∀ K : Set H.Surface, IsClosed K →
      Disjoint K H.baseRay → K ⊆ closure (K \ (H.alphaSet ∪ H.betaSet)) →
      (∀ s ∈ K, s ∉ A → (∀ i, r ≤ dist (e s) (e (c i))) → (∀ a ∈ F, r ≤ dist (e s) (e a)) →
        K ∈ 𝓝 s) →
      ∀ s ∈ K, (∃ i, dist (e s) (e (c i)) ≤ ε / 2) ∨ ∃ a ∈ F, dist (e s) (e a) ≤ ε / 2 := by
    intro c
    have hD : IsClosed (F ∪ range c) := hF.union (finite_range c).isClosed
    have hDe : IsCompact (e '' (F ∪ range c)) := hD.isCompact.image he
    obtain ⟨b, hb, hbc⟩ := exists_mem_baseRay_notMem H (finite_range c)
    have hbA : b ∉ A := fun h => by
      obtain ⟨hsrc, hoff⟩ := DomainFiniteness.baseRay_subset H hb
      rcases hAC h with h | h
      · exact hoff h
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (H.circle_spec.1 j).2 hj hsrc
    have hsdiff : Aᶜ \ (F ∪ range c) = Aᶜ \ range c := by
      rw [← sdiff_sdiff, sdiff_eq_left.2 (disjoint_compl_left.mono_right hFA)]
    obtain ⟨W', hW', htrap⟩ := exists_trap_mem_nhdsSet (b := b) hA hD
      (hsdiff ▸ RiemannSurface.Trap.isPreconnected_sdiff_finite hA.isOpen_compl hAc
        (finite_range c)) hAC (fun p U hU => DomainFiniteness.exists_cover H p hU)
      (by rw [hsdiff]; exact ⟨hbA, hbc⟩) (W := e ⁻¹' cthickening (ε / 2) (e '' (F ∪ range c)))
      (mem_of_superset ((isOpen_thickening.preimage he).mem_nhdsSet.2
        (image_subset_iff.1 (self_subset_thickening (half_pos hε) (e '' (F ∪ range c)))))
        (preimage_mono (thickening_subset_cthickening _ _))) (isClosed_cthickening.preimage he)
    obtain ⟨r, hr, hrW⟩ := hDe.exists_thickening_subset_open
      ((isOpen_interior (s := W')).isClosed_compl.isCompact.image he).isClosed.isOpen_compl (by
        rintro _ ⟨a, ha, rfl⟩ ⟨a', ha', h⟩
        exact ha' (hinj h ▸ subset_interior_iff_mem_nhdsSet.2 hW' ha))
    have hrad : ∀ s ∉ W', ∀ a ∈ F ∪ range c, r ≤ dist (e s) (e a) := fun s hs a ha =>
      le_of_not_gt fun h => hrW (mem_thickening_iff.2 ⟨e a, mem_image_of_mem e ha, h⟩)
        ⟨s, fun h => hs (interior_subset h), rfl⟩
    refine ⟨r, hr, fun K hK hKb hd hopen s hs => ?_⟩
    have hsW := htrap K hK (disjoint_right.1 hKb hb) hd (fun p hp hp' => hopen p hp
      (fun h => hp' (.inl h)) (fun i => hrad p (fun h => hp' (.inr h)) _ (.inr ⟨i, rfl⟩))
      fun a ha => hrad p (fun h => hp' (.inr h)) a (.inl ha)) hs
    rw [mem_preimage, hDe.cthickening_eq_biUnion_closedBall (half_pos hε).le] at hsW
    obtain ⟨_, ⟨a, ha | ⟨i, rfl⟩, rfl⟩, h⟩ := mem_iUnion₂.1 hsW
    exacts [.inr ⟨a, ha, h⟩, .inl ⟨i, h⟩]
  choose r hr hfill using hstep
  have hnhds : ∀ c : Fin g → H.Surface,
      {c' : Fin g → H.Surface | ∀ i, dist (e (c' i)) (e (c i)) < min (r c / 2) (ε / 2)} ∈ 𝓝 c :=
    fun c => eventually_all.2 fun i => (he.comp (continuous_apply i)).continuousAt.preimage_mem_nhds
      (ball_mem_nhds _ (lt_min (half_pos (hr c)) (half_pos hε)))
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover _ fun c _ => hnhds c
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ > 0, ∀ c ∈ T, δ ≤ r c / 2 := by
    rcases T.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨c, hc, hmin⟩ := T.exists_min_image (fun c => r c / 2) h
      exact ⟨_, half_pos (hr c), hmin⟩
  refine ⟨δ, hδ, fun c' K hK hKb hd hopen s hs => ?_⟩
  obtain ⟨c, hcT, hc⟩ := mem_iUnion₂.1 (hT (mem_univ c'))
  have hc' : ∀ i, dist (e (c' i)) (e (c i)) < min (r c / 2) (ε / 2) := hc
  rcases hfill c K hK hKb hd (fun p hp hpA hfar hfarF => hopen p hp hpA (fun i => by
    have := dist_triangle (e p) (e (c' i)) (e (c i))
    linarith [hfar i, hδle c hcT, (lt_min_iff.1 (hc' i)).1]) fun a ha => by
    linarith [hfarF a ha, hδle c hcT, hr c]) s hs with ⟨i, hi⟩ | ⟨a, ha, hi⟩
  · refine .inl ⟨i, ?_⟩
    have := dist_triangle_right (e s) (e (c' i)) (e (c i))
    linarith [(lt_min_iff.1 (hc' i)).2]
  · exact .inr ⟨a, ha, by linarith⟩

end BorderedFloer.Isotopy
