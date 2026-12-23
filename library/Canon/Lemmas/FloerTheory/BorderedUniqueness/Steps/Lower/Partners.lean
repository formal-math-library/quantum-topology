/-
The partners and the pairs of a slide of lower circles, with no cycle of steps.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Witness
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Partners.Acyclic
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Partners.Census
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Partners.Copies
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Partners.Pairs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Partners.Windows

/-!
# Partners of a slide of lower circles

For a thin band sum and a small wave the generators with the wave are near those with the lower
circles, those with the band sum are these and pairs, and the non-negative domains of the steps of
the slide back to the lower circles form no cycle.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.eventually_slidePartners`: partners, pairs and no cycle.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.HS
open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness bandCurve)
open FarFloer.Based (BasedDiagram)
open FarFloer.Based.Isotopy (IsDiagramFamily)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {D : BasedDiagram}

/-- A tuple on the fixed circles whose points count in the windows as given angles. -/
theorem isInWindows_mk {circ : D.Surface → Fin D.d} {lo hi : D.Surface → ℝ} {t : Fin D.d → ℝ}
    {y : Fin D.d → D.Surface} (hy : ∀ l, y l ∈ range (D.upper l))
    (h : ∀ l θ, D.upper l (Circle.exp θ) = y l → ∀ p ∈ circleSet D.upper ∩ circleSet D.lower,
      circ p = l → windowCount (lo p) (hi p) θ = windowCount (lo p) (hi p) (t l)) :
    IsInWindows D circ lo hi t (SymmetricProductSpace.mk y) := by
  intro A hA p hp
  have hy' : ∀ l, ∃ θ, D.upper l (Circle.exp θ) = y l := fun l => by
    obtain ⟨u, hu⟩ := hy l
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    exact ⟨θ, hu⟩
  choose θ hθ using hy'
  have : T2Space D.Surface := RiemannSurface.toT2Space
  rw [windowCount_eq_of_exp_eq (exp_eq_of_mk_eq D.isCurveFamily_upper
    (hA.trans (congrArg SymmetricProductSpace.mk (funext hθ).symm)) (circ p))]
  exact h _ _ (hθ _) p hp rfl

/-- **The partners and the pairs of a slide.**  For thin band sums and small waves there are
partners and pairs near the crossings, and the steps of the slide back form no cycle. -/
theorem eventually_slidePartners {Q : Set D.Surface}
    {G : Fin D.d → ℝ × ℝ → D.Surface} (hG : IsBandFamily (range D.w ∪ Q) G)
    (hcore : ∀ k, range (D.lower k) = range fun u => G k (u, 0))
    (hwit : IsCircleWitness (range D.w) Q D.lower D.upper)
    {s j : Fin D.d} {ψ : ℝ × ℝ → D.Surface} {u₀ w₀ δ : ℝ}
    (hψ : IsBandPath G (circleSet D.upper) s j ψ u₀ w₀ δ)
    (hψK : Disjoint (pathRect ψ δ 1) (range D.w ∪ Q)) {U : D.Surface → Set D.Surface}
    (hU : ∀ p ∈ circleSet D.lower ∩ circleSet D.upper, U p ∈ 𝓝 p) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c, IsBandSum G s j ψ u₀ w₀ ε η c →
      ∀ (hc : IsDiagramFamily D c) (hcβ : CurveFamily.Crosses c D.upper),
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ (hM : IsDiagramFamily D (bandCurve G (τ, 0)))
        (hMβ : CurveFamily.Crosses (bandCurve G (τ, 0)) D.upper),
        ∃ (E : Type) (_ : Fintype E) (σ : D.Generator ≃ WaveGenerator hM hMβ)
          (e : D.Generator ⊕ (E ⊕ E) ≃ SlidGenerator hc hcβ),
          IsSlidePartners σ e U s j w₀ η ∧ ∀ p, ¬ Relation.TransGen (SlideStep σ e) p p := by
  have : Nonempty (Fin D.d) := ⟨⟨0, D.d_pos⟩⟩
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have : T2Space D.Surface := RiemannSurface.toT2Space
  have ha := D.isCurveFamily_upper
  have hb := D.isCurveFamily_lower
  have hab : CurveFamily.Crosses D.upper D.lower := MOV.crosses_symm D.crosses
  have hadm : D.IsAdmissible := FarFloer.Based.isAdmissible_of_isCircleWitness hwit
  have hU' : ∀ p ∈ circleSet D.upper ∩ circleSet D.lower, U p ∈ 𝓝 p := fun p hp =>
    hU p ⟨hp.2, hp.1⟩
  have hδ := hψ.pos
  have hδ' := hψ.lt
  have hwT : range D.w ⊆ univ \ (circleSet D.upper ∪ circleSet D.lower) := by
    rintro _ ⟨k, rfl⟩
    exact ⟨trivial, fun h => D.w_notMem k h.symm⟩
  obtain ⟨Qf, Kw, circ, lo, hi, ch, q, side, hwQ, hfar, hKA, hside⟩ :=
    hψ.exists_windows hG hcore ha hb hab (finite_range D.w) hwT
      ((hψK.mono_right subset_union_left).symm)
  obtain ⟨τ₀, hτ₀, hcopies⟩ := exists_nearCopies ha D.upper_isSmoothEmbedding
    D.lower_isSmoothEmbedding hab hG hcore hfar hU'
  have hlowK : ∀ k u, G k (u, 0) ∉ Kw := fun k u h => by
    have hm : G k (u, 0) ∈ range (D.lower k) := by rw [hcore]; exact ⟨u, rfl⟩
    exact disjoint_left.1 hfar.disjoint h (mem_iUnion.2 ⟨k, hm⟩)
  choose τk hτk hτkK using fun k =>
    exists_pos_forall_notMem (hG.isBand k) hfar.isCompact.isClosed (hlowK k)
  have hsmall : ∀ {r : ℝ}, 0 < r → ∀ᶠ t in 𝓝[>] (0 : ℝ), t < r := fun hr =>
    nhdsWithin_le_nhds (Iio_mem_nhds hr)
  have hbands : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, t < τk k := eventually_all.2 fun k => hsmall (hτk k)
  filter_upwards [hψ.eventually_disjoint_pathRect hfar.isCompact.isClosed hKA,
    hsmall (show 0 < δ / 4 by linarith)] with ε hεK hεδ
  filter_upwards [hbands, hsmall hτ₀, hsmall hδ, self_mem_nhdsWithin] with η hηK hητ hηδ hη0
    c hcs hc hcβ
  have hη0' : 0 < η := hη0
  have hη1 : |η| < 1 := by rw [abs_of_pos hη0']; linarith
  have hcf : IsCurveFamily c :=
    D.isCurveFamily_of_isSmoothEmbedding hc.isSmoothEmbedding hc.disjoint
  obtain ⟨θ₁, θ₂, htimes, hκ0, hκ1, hjumps⟩ := hcs.exists_census hψ hG hcf hεδ.le hηδ.le
  obtain ⟨hb'c, hb'⟩ := isCurveFamily_shift hG hη1
  obtain ⟨T, hT, hTidx⟩ := hcopies (fun _ _ => η) (fun _ => differentiable_const _)
    (fun _ _ => rfl) (fun _ _ => ⟨by rwa [abs_of_pos hη0'], by simp [hτ₀]⟩) _ hb'c hb'
  obtain ⟨E, hE, pos, e₀, hinjpos, hpos, hposx, hend, hpair⟩ := hcs.exists_pairs hψ hG
    (by linarith) hηδ.le hcore hb'c hb' ha hb hcf hab hT
    fun p hp => ⟨(hTidx p hp).1, fun k => ⟨((hTidx p hp).2 k).1, ((hTidx p hp).2 k).2.1⟩⟩
  have := Fintype.ofFinite E
  -- the band sum is off the windows
  have hcK : Disjoint (circleSet c) Kw := by
    refine disjoint_left.2 fun z hz hzK => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 hz
    rcases eq_or_ne k s with rfl | hks
    · obtain ⟨g, -, -, -, hg, -, hr⟩ := hcs.range_slid
      rw [hr] at hk
      rcases hk with (⟨u, -, rfl⟩ | ⟨u, -, rfl⟩) | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact hlowK _ u hzK
      · exact hτkK j u η (by rw [abs_of_pos hη0']; exact hηK j) hzK
      all_goals
        refine disjoint_left.1 hεK ⟨_, ⟨abs_le.1 ?_, hy.1, hy.2.trans (by linarith)⟩, rfl⟩ hzK
        simp only [abs_neg, abs_of_pos (hg y hy).1]
        exact (hg y hy).2
    · rw [hcs.range_other k hks] at hk
      obtain ⟨u, rfl⟩ := hk
      exact hlowK k u hzK
  filter_upwards [hbands, hsmall hτ₀, hsmall (show 0 < δ / 2 by linarith),
    self_mem_nhdsWithin] with τ hτK hττ hτδ hτ0 hM hMβ
  have hτ0' : 0 < τ := hτ0
  have hv : |((τ, 0) : ℝ × ℝ).1| + |((τ, 0) : ℝ × ℝ).2| < 1 := by
    simp only [abs_of_pos hτ0', abs_zero, add_zero]; linarith
  have hMf : IsCurveFamily (bandCurve G (τ, 0)) :=
    D.isCurveFamily_of_isSmoothEmbedding hM.isSmoothEmbedding hM.disjoint
  have hwave : ∀ t, |Isotopy.wave (τ, 0) t| ≤ τ := fun t =>
    (Isotopy.abs_wave_le _ t).trans (by simp [abs_of_pos hτ0'])
  obtain ⟨TM, hTM, hTMidx⟩ := hcopies (fun _ => Isotopy.wave (τ, 0))
    (fun _ => (Isotopy.contDiff_wave _).differentiable (by simp))
    (fun _ => Isotopy.periodic_wave _)
    (fun _ t => ⟨(hwave t).trans_lt hττ, by
      rw [(Isotopy.hasDerivAt_wave (τ, 0) t).deriv]
      exact (Isotopy.abs_wave_le _ t).trans_lt (by simpa [abs_of_pos hτ0'] using hττ)⟩)
    _ hMf fun k t => hG.bandCurve_exp hv k t
  obtain ⟨σ₀, hσ₀⟩ := exists_generatorEquiv (A := range ∘ D.upper) (B := range ∘ D.lower)
    (C := range ∘ bandCurve G (τ, 0)) ha.disjoint hMf.disjoint hTM
    fun p hp k => ⟨((hTMidx p hp).2 k).1, ((hTMidx p hp).2 k).2.1⟩
  let flipX : D.Generator ≃ ↥(torus (range ∘ D.upper) ∩ torus (range ∘ D.lower)) :=
    Equiv.setCongr (inter_comm _ _)
  let σ : D.Generator ≃ WaveGenerator hM hMβ :=
    flipX.trans (σ₀.trans (Equiv.setCongr (inter_comm _ _)))
  let e : D.Generator ⊕ (E ⊕ E) ≃ SlidGenerator hc hcβ :=
    (Equiv.sumCongr flipX (Equiv.refl _)).trans (e₀.trans (Equiv.setCongr (inter_comm _ _)))
  have hel : ∀ x, (e (.inl x)).1 = x.1 := fun x => (hposx (flipX x)).2
  refine ⟨E, inferInstance, σ, e, ⟨fun x => ?_, fun m => hpair m⟩, ?_⟩
  · obtain ⟨⟨p, hp, hpx⟩, q', hq', hqx⟩ := x.2
    obtain ⟨π', hπ'⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q').1 (hpx.trans hqx.symm)
    have hpu : ∀ k, p k ∈ range (D.upper (π'.symm k)) := fun k => by
      have := hq' (π'.symm k)
      simpa [hπ'] using this
    have hmem : ∀ k, p k ∈ circleSet D.upper ∩ circleSet D.lower := fun k =>
      ⟨mem_iUnion.2 ⟨_, hpu k⟩, mem_iUnion.2 ⟨k, hp k⟩⟩
    refine ⟨hel x, π'.symm, p, TM ∘ p, hpx.symm, ?_, fun k => ⟨⟨hp k, hpu k⟩,
      ⟨((hTMidx _ (hmem k)).2 k).2.1 (hp k), ((hTMidx _ (hmem k)).2 _).1 (hpu k)⟩,
      (hTMidx _ (hmem k)).1⟩⟩
    refine (hσ₀ (flipX x) q' hq' hqx).trans ?_
    exact ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨π', by rw [hπ']; rfl⟩).symm
  -- positions and their angles
  have hθ : ∀ i l, ∃ t, D.upper l (Circle.exp t) = pos i l := fun i l => by
    obtain ⟨u, hu⟩ := (hpos i l).1
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    exact ⟨t, hu⟩
  choose ang hang using hθ
  let fl : D.Generator ⊕ E → ↥(torus (range ∘ D.upper) ∩ torus (range ∘ D.lower)) ⊕ E :=
    Sum.map flipX id
  have hcross : ∀ i l, pos i l ∈ circleSet D.upper ∩ circleSet D.lower := fun i l =>
    ⟨mem_iUnion.2 ⟨l, (hpos i l).1⟩, (hpos i l).2⟩
  have hnear : ∀ i (y : Fin D.d → D.Surface),
      (∀ l, y l = pos i l ∨ y l = T (pos i l) ∨ y l = TM (pos i l)) →
      IsInWindows D circ lo hi (ang i) (SymmetricProductSpace.mk y) := by
    intro i y hy
    refine isInWindows_mk (fun l => ?_) fun l θ hθ p hp hpl => ?_
    · rcases hy l with h | h | h <;> rw [h]
      exacts [(hpos i l).1, ((hTidx _ (hcross i l)).2 l).1 (hpos i l).1,
        ((hTMidx _ (hcross i l)).2 l).1 (hpos i l).1]
    · rcases hy l with h | h | h <;> rw [h] at hθ
      · exact windowCount_eq_of_exp_eq (ha.injective l (hθ.trans (hang i l).symm))
      · exact ((hTidx _ (hcross i l)).2 l).2.2 _ _ (hang i l) hθ p hp hpl
      · exact ((hTMidx _ (hcross i l)).2 l).2.2 _ _ (hang i l) hθ p hp hpl
  -- the rows beside the band
  set C' := circleSet D.upper ∪ circleSet D.lower ∪ circleSet (bandCurve G (τ, 0))
  have hclosed : ∀ {c' : Fin D.d → Circle → D.Surface}, IsCurveFamily c' →
      IsClosed (circleSet c') := fun h' =>
    isClosed_iUnion_of_finite fun k => (isCompact_range (h'.continuous k)).isClosed
  have hrow : ∀ x, |x| ≤ δ / 2 → ψ (x, δ / 2) ∉ C' := by
    intro x hx hmem
    have hy : δ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rcases hmem with (h | h) | h
    · exact hψ.notMem_of_mem (by linarith) (Ioo_subset_Icc_self hy) h
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      rw [hcore] at hk
      obtain ⟨u, hu⟩ := hk
      exact hψ.apply_ne_core hG (by linarith) hy k u hu.symm
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      rw [hG.range_bandCurve] at hk
      obtain ⟨u, hu⟩ := hk
      rcases hψ.band_of_apply_eq hG (show |x| ≤ δ by linarith) (Ioo_subset_Icc_self hy)
          (p := (u, Isotopy.wave (τ, 0) u)) ((hwave u).trans (by linarith)) hu.symm with
        ⟨-, -, hy', -⟩ | ⟨hy', -⟩
      · have := abs_le.1 (hwave u)
        dsimp only at hy'
        linarith
      · linarith
  have hθoff : ∀ θ ∈ ({θ₁, θ₂} : Set ℝ),
      c s (Circle.exp θ) ∉ circleSet D.upper ∪ circleSet (bandCurve G (τ, 0)) := by
    intro θ hθ h
    obtain ⟨x, hx, he⟩ := htimes θ hθ
    exact hrow x (by linarith) (he ▸ h.imp_left Or.inl)
  -- the census
  have hloc : ∀ {z : D.Surface}, z ∈ circleSet D.upper →
      (z ∈ range (D.lower s) ∨ z ∈ range fun u => G j (u, η)) → z ∈ range (c s) :=
    fun {z} hz hz' => (hcs.mem_range_iff hψ hG (by linarith) hηδ.le hz).2 (by rwa [← hcore s])
  have hcoord : ∀ (t : Fin D.d → ℝ) (y : Fin D.d → D.Surface), (∀ k, y k ∈ range (c k)) →
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) = SymmetricProductSpace.mk y →
      c s (Circle.exp (t s)) = y s := fun t y hy he =>
    congrFun (eq_of_mk_eq_of_subordinate hcf.disjoint (fun k => mem_range_self _) hy he) s
  have hκpair : ∀ (p : Fin D.d → D.Surface) (v w : ℝ) (t : Fin D.d → ℝ),
      (∀ k, k ≠ s → k ≠ j → p k ∈ range (D.lower k) ∩ circleSet D.upper) →
      G j (v, η) ∈ circleSet D.upper →
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) =
        SymmetricProductSpace.mk (update (update p s (G j (v, η))) j (G j (w, 0))) →
      windowCount θ₁ θ₂ (t s) = 1 := by
    intro p v w t hp hv he
    refine hκ1 (t s) v ((hcoord t _ (fun k => ?_) he).trans ?_)
    · rcases eq_or_ne k j with rfl | hkj
      · rw [update_self, hcs.range_other _ hψ.ne.symm]
        exact ⟨w, rfl⟩
      rcases eq_or_ne k s with rfl | hks
      · rw [update_of_ne hkj, update_self]
        exact hloc hv (Or.inr ⟨v, rfl⟩)
      · rw [update_of_ne hkj, update_of_ne hks, hcs.range_other k hks, ← hcore]
        exact (hp k hks hkj).1
    · rw [update_of_ne hψ.ne, update_self]
  refine not_transGen_self_of_census (par := fun i => ang (fl i)) hadm hfar hwQ
    (disjoint_union_left.2 ⟨hcK, ?_⟩) hside ?_ ?_ ⟨hθoff _ (Or.inl rfl), hθoff _ (Or.inr rfl)⟩
    hel ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine disjoint_left.2 fun z hz hzK => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 hz
    rw [hG.range_bandCurve] at hk
    obtain ⟨u, rfl⟩ := hk
    exact hτkK k u _ ((hwave u).trans_lt (hτK k)) hzK
  · -- off the band sum the row is in one region
    intro f hf
    have hoff : ∀ x ∈ Icc (-(δ / 2)) (δ / 2), ψ (x, δ / 2) ∈
        (univ \ (circleSet D.lower ∪ circleSet (bandCurve G (τ, 0)))) \ circleSet D.upper :=
      fun x hx => ⟨⟨trivial, fun h => hrow x (abs_le.2 hx) (h.elim (fun h => Or.inl (Or.inr h))
        Or.inr)⟩, fun h => hrow x (abs_le.2 hx) (Or.inl (Or.inl h))⟩
    have hcont : ContinuousOn (fun x => ψ (x, δ / 2)) (Icc (-(δ / 2)) (δ / 2)) := fun x hx =>
      ((hψ.continuousAt ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith, by linarith⟩).comp
        (f := fun x => ((x, δ / 2) : ℝ × ℝ)) (by fun_prop)).continuousWithinAt
    refine hf _ (hoff _ (left_mem_Icc.2 (by linarith))) _ ?_
    exact (isPreconnected_Icc.image _ hcont).subset_connectedComponentIn
      (mem_image_of_mem _ (left_mem_Icc.2 (by linarith)))
      (by rintro _ ⟨x, hx, rfl⟩; exact hoff x hx)
      (mem_image_of_mem _ (right_mem_Icc.2 (by linarith)))
  · intro f hf
    set D' := circleSet c ∪ circleSet (bandCurve G (τ, 0))
    have hset : ((circleSet D.upper ∪ circleSet D.lower) ∪ D')ᶜ =
        (univ \ (circleSet D.upper ∪ circleSet D.lower)) \ D' := by
      ext z
      simp only [mem_compl_iff, mem_union, Set.mem_sdiff, mem_univ, true_and, not_or]
    refine hjumps ((circleSet D.upper ∪ circleSet D.lower) ∪ D') C'
      (((hclosed ha).union (hclosed hb)).union ((hclosed hcf).union (hclosed hMf)))
      (((hclosed ha).union (hclosed hb)).union (hclosed hMf)) ?_ hrow f (hset ▸ hf)
    rintro z (h | h | h)
    · exact Or.inr (Or.inl h)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      rcases eq_or_ne k s with rfl | hks
      · exact Or.inl hk
      · rw [hcs.range_other k hks, ← hcore] at hk
        exact Or.inr (Or.inl (Or.inr (mem_iUnion.2 ⟨k, hk⟩)))
    · exact Or.inr (Or.inr h)
  · rintro (x | m)
    · show IsInWindows D circ lo hi (ang (.inl (flipX x))) (e (.inl x)).1
      rw [hel x, ← show SymmetricProductSpace.mk (pos (.inl (flipX x))) = x.1 from (hposx _).1]
      exact hnear _ _ fun l => Or.inl rfl
    · obtain ⟨y, hy, hye⟩ := hend m (.inl m) (by simp)
      show IsInWindows D circ lo hi (ang (.inr m)) (e₀ (.inr (.inl m))).1
      rw [hye]
      exact hnear _ _ fun l => (hy l).imp_right Or.inl
  · intro x
    show IsInWindows D circ lo hi (ang (.inl (flipX x))) (σ₀ (flipX x)).1
    rw [hσ₀ (flipX x) _ (fun l => (hpos _ l).1) (hposx _).1]
    exact hnear _ _ fun l => Or.inr (Or.inr rfl)
  · intro m
    obtain ⟨y, hy, hye⟩ := hend m (.inr m) (by simp)
    show IsInWindows D circ lo hi (ang (.inr m)) (e₀ (.inr (.inr m))).1
    rw [hye]
    exact hnear _ _ fun l => (hy l).imp_right Or.inl
  · intro i i' hii
    refine (flipX.injective.sumMap injective_id) (hinjpos (funext fun l => ?_))
    have hp := hcross (fl i) l
    have hcirc : circ (pos (fl i) l) = l := hfar.circ_eq ha hp (hpos _ l).1
    have h := hii _ hp
    rw [hcirc] at h
    exact (hfar.eq_of_windowCount ha hp (hcross _ l) (hang _ l) (hang _ l) h.symm).symm
  · rintro (x | m) t ht
    · obtain ⟨p, hp, hpx⟩ := x.2.1
      obtain ⟨q', hq', hqx⟩ := x.2.2
      have hps : p s ∈ circleSet D.upper := by
        obtain ⟨π', hπ'⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q').1 (hpx.trans hqx.symm)
        have := hq' (π'.symm s)
        exact mem_iUnion.2 ⟨π'.symm s, by simpa [hπ'] using this⟩
      have hys : ∀ k, p k ∈ range (c k) := fun k => by
        rcases eq_or_ne k s with rfl | hks
        · exact hloc hps (Or.inl (hp _))
        · rw [hcs.range_other k hks, ← hcore]
          exact hp k
      obtain ⟨u, hu⟩ := (hcore s).subset (hp s)
      exact hκ0 (t s) u ((hcoord t p hys (ht.trans ((hel x).trans hpx.symm))).trans hu.symm)
    · obtain ⟨w, w', u, u', p, -, -, -, -, -, -, hl', -, hw', -, -, hp, hfst, -⟩ := hpair m
      obtain ⟨l, hl⟩ := mem_iUnion.1 hw'
      exact hκpair p u' w t hp (mem_iUnion.2 ⟨l, hl' l hl⟩) (ht.trans hfst)
  · intro m t ht
    obtain ⟨w, w', u, u', p, -, -, -, -, -, hl, -, hw, -, -, -, hp, -, hsnd⟩ := hpair m
    obtain ⟨l, hl₁⟩ := mem_iUnion.1 hw
    exact hκpair p u w' t hp (mem_iUnion.2 ⟨l, hl l hl₁⟩) (ht.trans hsnd)
  · intro t ht
    have hπmem : ∀ k, G k (π, 0) ∈ range (c k) := fun k => by
      rcases eq_or_ne k s with rfl | hks
      · obtain ⟨g, -, -, -, -, -, hr⟩ := hcs.range_slid
        rw [hr]
        refine Or.inl (Or.inl ⟨π + 2 * π, ⟨?_, ?_⟩, (hG.isBand _).periodic π 0⟩) <;>
          linarith [hψ.start.1, hψ.start.2]
      · rw [hcs.range_other k hks]
        exact ⟨π, rfl⟩
    exact hκ0 (t s) π (hcoord t _ hπmem ht)

end FloerTheory.BorderedUniqueness.Lower

end
