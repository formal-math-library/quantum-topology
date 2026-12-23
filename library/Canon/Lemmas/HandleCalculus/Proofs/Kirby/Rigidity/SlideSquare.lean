/-
The filled square of a slide in the level above the other handles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.SlideFill
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.SlideWindow
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.SweepLevels

/-!
# The square of a slide in the level above the other handles

Let a cut have below it exactly the zeros of index at most two other than the one of the tube `i`
of a node of the field.  Let a slide in the level go over a tube which is the side of a box at one
of the others, and avoid their cores.  Followed to the level of the cut, the domain of the slide
becomes the filled thickened square: the hole is closed by the ascending circle of the box.

## Main results

* `HandleCalculus.mem_crossed_of_level`: what crosses the cut.
* `HandleCalculus.exists_filledSquare`: the filled square.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {N : Node M} {b : M → ℝ}
  {i : Fin N.count}

omit [T2Space M] [CompactSpace M] in
/-- The cores of the tubes of a node run to the centres of the boxes. -/
theorem tendsto_tube_core (hN : IsFieldNode X φ N) {c : Fin N.count → ℂ × ℂ → M}
    (hc : ∀ i, IsFlowBox φ (c i))
    (hside : ∀ i s w, ∃ t, φ t (c i ((Circle.exp s : ℂ), squash w)) = N.tube i (s, w))
    (k : Fin N.count) (s : ℝ) :
    Tendsto (fun t => φ t (N.tube k (s, 0))) atTop (𝓝 (c k 0)) := by
  obtain ⟨t, ht⟩ := hside k s 0
  rw [← ht, (tendsto_flow_iff hN.isFlow t).1, squash_zero]
  exact box_tendsto_center (hc k) (by rw [Circle.norm_coe]; exact one_lt_two)

/-- A point of the level off the other cores crosses the cut above the other handles. -/
theorem mem_crossed_of_level (hf : IsMorseFunction (𝓡 4) f) (hX : IsPseudoGradient f X)
    (hN : IsFieldNode X φ N) (hb : IsFlowCut X b)
    (hneg : ∀ p k, IsLinearZero X p k → (b p < 0 ↔
      k ≤ 2 ∧ ¬Tendsto (fun t => φ t (N.tube i (0, 0))) atTop (𝓝 p)))
    {x : M} (hx : x ∈ N.level) (hoff : ∀ k, k ≠ i → ∀ s, x ≠ N.tube k (s, 0)) :
    x ∈ IsFlowCut.crossed φ b := by
  have hφ := hN.isFlow
  obtain ⟨c, hc, -, hcen, hside⟩ := hN.exists_boxes
  obtain ⟨⟨a, ha, hta⟩, z, hz, htz⟩ := exists_limits hf hX hφ x
  obtain ⟨hna, hpz⟩ := (hN.isFlowCut.mem_crossed_iff hφ ha hz hta htz).1
    ⟨0, by rw [hφ.map_zero]; exact hx⟩
  have hcore := tendsto_tube_core hN hc hside
  refine (hb.mem_crossed_iff hφ ha hz hta htz).2 ⟨?_,
    (hb.ne_zero_of_field_eq_zero hz).lt_or_gt.resolve_left fun hbz => ?_⟩
  · obtain ⟨m, hm⟩ := hN.isLinearZero a ha
    have hm1 := (hN.neg_iff a m hm).1 hna
    refine (hneg a m hm).2 ⟨hm1.trans one_le_two, fun h => ?_⟩
    rw [tendsto_nhds_unique h (hcore i 0)] at hm
    exact absurd (hm.unique ((hcen _).2 ⟨i, rfl⟩)) (by omega)
  · obtain ⟨m, hm⟩ := hN.isLinearZero z hz
    obtain ⟨hm2, hni⟩ := (hneg z m hm).1 hbz
    obtain rfl : m = 2 := by
      by_contra hne
      exact lt_asymm hpz ((hN.neg_iff z m hm).2 (by omega))
    obtain ⟨k, rfl⟩ := (hcen z).1 hm
    have hki : k ≠ i := fun e => hni (e ▸ hcore i 0)
    have hne : x ≠ c k 0 := fun e => hN.isFlowCut.ne_zero_of_field_eq_zero hz (e ▸ hx)
    obtain ⟨t, u, hu, ht⟩ := exists_flow_eq_core (hc k) hφ
      (hφ.eq_self_of_field_eq_zero hN.contMDiff_field hz) hne htz
    obtain ⟨s, hs⟩ := Circle.exp_surjective ⟨u, mem_sphere_zero_iff_norm.2 hu⟩
    obtain ⟨t', ht'⟩ := hside k s 0
    refine hoff k hki s ?_
    rw [hs, squash_zero, show ((⟨u, mem_sphere_zero_iff_norm.2 hu⟩ : Circle) : ℂ) = u from rfl,
      ← ht, ← hφ.map_add] at ht'
    have h0 : N.cut (φ (t' + t) x) = 0 := by rw [ht']; exact hN.isTubeSystem.mem k _
    rw [← ht', hN.isFlowCut.eq_of_zero hφ (show N.cut (φ 0 x) = 0 by rw [hφ.map_zero]; exact hx) h0
      |>.symm, hφ.map_zero]

omit [T2Space M] [CompactSpace M] in
/-- Two points of the level with one crossing of another cut are equal. -/
theorem eq_of_crossPoint_eq (hN : IsFieldNode X φ N) {x y : M} (hx : x ∈ N.level)
    (hy : y ∈ N.level) (e : crossPoint φ b x = crossPoint φ b y) : x = y := by
  rw [← (crossPoint_crossPoint (h := b) hN.isFlowCut hN.isFlow hx).2, e,
    (crossPoint_crossPoint (h := b) hN.isFlowCut hN.isFlow hy).2]

/-- The orbit of a point of an ascending circle crosses the cut and does not meet the level of the
node. -/
theorem axis_mem_crossed (hf : IsMorseFunction (𝓡 4) f) (hX : IsPseudoGradient f X)
    (hN : IsFieldNode X φ N) (hb : IsFlowCut X b) {c : ℂ × ℂ → M} (hc : IsFlowBox φ c)
    (hneg : ∀ p k, IsLinearZero X p k → (b p < 0 ↔
      k ≤ 2 ∧ ¬Tendsto (fun t => φ t (N.tube i (0, 0))) atTop (𝓝 p)))
    (hp : IsLinearZero X (c 0) 2)
    (hpi : ¬Tendsto (fun t => φ t (N.tube i (0, 0))) atTop (𝓝 (c 0))) {v : ℂ}
    (hv : v ≠ 0) (hv2 : ‖v‖ < 2) :
    c (0, v) ∈ IsFlowCut.crossed φ b ∧ c (0, v) ∉ IsFlowCut.crossed φ N.cut := by
  have hφ := hN.isFlow
  have h0 := hp.field_eq_zero
  have hbot := hc.tendsto_snd hv2
  obtain ⟨-, z, hz, htz⟩ := exists_limits hf hX hφ (c (0, v))
  have hpos : 0 < N.cut (c 0) :=
    (hN.isFlowCut.ne_zero_of_field_eq_zero h0).lt_or_gt.resolve_left fun h =>
      absurd ((hN.neg_iff _ 2 hp).1 h) (by norm_num)
  refine ⟨(hb.mem_crossed_iff hφ h0 hz hbot htz).2 ⟨(hneg _ 2 hp).2 ⟨le_rfl, hpi⟩,
    (hb.ne_zero_of_field_eq_zero hz).lt_or_gt.resolve_left fun hbz => ?_⟩,
    fun h => lt_asymm hpos ((hN.isFlowCut.mem_crossed_iff hφ h0 hz hbot htz).1 h).1⟩
  obtain ⟨m, hm⟩ := hN.isLinearZero z hz
  obtain rfl : m = 2 := by
    by_contra hne
    have := ((hneg z m hm).1 hbz).1
    exact not_tendsto_of_isFlowCut hN.isFlowCut hφ hpos ((hN.neg_iff z m hm).2 (by omega))
      hbot htz
  have e := hN.noConnection _ _ z 2 hp le_rfl hm hbot htz
  rw [e] at hbot
  have hzp : z = c 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun t => (hφ.eq_self_of_field_eq_zero hN.contMDiff_field hz t).symm)
    hbot
  exact hv (congrArg Prod.snd (hc.injOn ⟨by simp, hv2⟩ (by simp [boxDomain]) (e.trans hzp)))

/-- The filled square of a slide in the level of the cut above the other handles. -/
theorem exists_filledSquare (hf : IsMorseFunction (𝓡 4) f) (hX : IsPseudoGradient f X)
    (hN : IsFieldNode X φ N) (hb : IsFlowCut X b)
    (hneg : ∀ p k, IsLinearZero X p k → (b p < 0 ↔
      k ≤ 2 ∧ ¬Tendsto (fun t => φ t (N.tube i (0, 0))) atTop (𝓝 p)))
    {A B : Node M} {e : Fin A.count ≃ Fin B.count} {i₀ j : Fin A.count} {Φ : ℂ × ℝ → M}
    (hs : A.IsSlideAlong B e i₀ j Φ) (hlev : A.level = N.level) {d : ℂ × ℂ → M}
    (hd : IsFlowBox φ d) (hp : IsLinearZero X (d 0) 2)
    (hne : ¬Tendsto (fun t => φ t (N.tube i (0, 0))) atTop (𝓝 (d 0)))
    (hside : ∀ s w, ‖w‖ ≤ 1 → ∃ t, φ t (d (boxSide (s, w))) = A.tube j (s, w))
    (hcore : ∀ k, k ≠ i → ∀ s, ∃ k₀ s₀, k₀ ≠ i₀ ∧ N.tube k (s, 0) = A.tube k₀ (s₀, 0)) :
    (∀ p ∈ crossingDomain, 2 ≤ ‖p.1‖ → Φ p ∈ IsFlowCut.crossed φ b) ∧
    ∃ Ξ : ℂ × ℝ → M, ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ Ξ crossingDomain ∧
      InjOn Ξ crossingDomain ∧
      (∀ p ∈ crossingDomain, Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) Ξ p)) ∧
      MapsTo Ξ crossingDomain {x | b x = 0} ∧
      (∀ p ∈ crossingDomain, 2 ≤ ‖p.1‖ → Ξ p = crossPoint φ b (Φ p)) ∧
      ∀ p ∈ crossingDomain, ∀ x ∈ N.level, x ∈ IsFlowCut.crossed φ b →
        crossPoint φ b x = Ξ p → x ∈ Φ '' slideDomain := by
  obtain ⟨-, hΦs, hΦi, hΦd, hΦA, hdis, -, hj, -, -, -⟩ := hs
  have hΦl : MapsTo Φ slideDomain N.level := hlev ▸ hΦA
  have hφ := hN.isFlow
  have hcd := isOpen_crossingDomain
  have hsd : IsOpen slideDomain := (isOpen_lt continuous_const continuous_fst.norm).inter hcd
  -- points off the unit circle cross
  have hcross : ∀ q ∈ slideDomain, 1 < ‖q.1‖ → Φ q ∈ IsFlowCut.crossed φ b := fun q hq h1 =>
    mem_crossed_of_level hf hX hN hb hneg (hΦl hq) fun k hk s hks => by
      obtain ⟨k, s, hk₀, e⟩ := hcore k hk s
      rw [e] at hks
      rcases eq_or_ne k j with rfl | hkj
      · rw [hj s 0 (by simp)] at hks
        have hmem : planarTube s 0 ∈ slideDomain := by
          have e1 : planarTube s 0 = ((Circle.exp s : ℂ), 0) := by simp [planarTube]
          have e2 := Circle.norm_coe (Circle.exp s)
          rw [e1]
          exact ⟨by rw [e2]; norm_num, (Complex.abs_re_le_norm _).trans_lt (by rw [e2]; norm_num),
            (Complex.abs_im_le_norm _).trans_lt (by rw [e2]; norm_num), by simp⟩
        rw [hΦi hq hmem hks] at h1
        simp [planarTube] at h1
      · exact disjoint_left.1 (hdis k hk₀ hkj) (mem_image_of_mem Φ hq)
          ⟨(s, 0), ⟨mem_univ _, by simp⟩, hks.symm⟩
  refine ⟨fun p hp h2 => hcross p ⟨by linarith, hp.1, hp.2.1, hp.2.2⟩ (by linarith), ?_⟩
  have hR : ∀ p ∈ crossingDomain, p.1 ≠ 0 → fillMap p ∈ slideDomain ∧
      Φ (fillMap p) ∈ IsFlowCut.crossed φ b := fun p hp h0 =>
    ⟨(fillMap_mem_slideDomain hp h0).1, hcross _ (fillMap_mem_slideDomain hp h0).1
      (fillMap_mem_slideDomain hp h0).2⟩
  set Ξ : ℂ × ℝ → M := fun p =>
    if p.1 = 0 then crossPoint φ b (d (fillBox p)) else crossPoint φ b (Φ (fillMap p)) with hΞ
  have hfill0 : ∀ {p : ℂ × ℝ}, p.1 = 0 → fillBox p = (0, (fillBox p).2) := fun h =>
    Prod.ext (by simp [fillBox, h]) rfl
  have hv0 : ∀ p, (fillBox p).2 ≠ 0 := fun p =>
    norm_ne_zero_iff.1 (by rw [(norm_fillBox p).2]; norm_num)
  have haxis : ∀ {p : ℂ × ℝ}, p.1 = 0 → d (fillBox p) ∈ IsFlowCut.crossed φ b ∧
      d (fillBox p) ∉ IsFlowCut.crossed φ N.cut := fun {p} h => by
    rw [hfill0 h]
    exact axis_mem_crossed hf hX hN hb hd hneg hp hne (hv0 p)
      ((norm_fillBox p).2.trans_lt one_lt_two)
  -- near the axis the square runs through the box
  have hnear : ∀ p ∈ crossingDomain, ‖p.1‖ < 1 / 2 →
      d (fillBox p) ∈ IsFlowCut.crossed φ b ∧ Ξ p = crossPoint φ b (d (fillBox p)) := by
    intro p hp hr
    rcases eq_or_ne p.1 0 with h0 | h0
    · exact ⟨(haxis h0).1, if_pos h0⟩
    obtain ⟨t, ht⟩ := hside (Complex.arg p.1) (fillNormal p) (norm_fillNormal_le hr.le hp.2.2)
    rw [hj _ _ (norm_fillNormal_le hr.le hp.2.2), ← fillMap_eq_planarTube (by linarith) h0,
      boxSide] at ht
    set y := d ((Circle.exp (Complex.arg p.1) : ℂ), squash (fillNormal p))
    have hy : y ∈ IsFlowCut.crossed φ b := by
      have h := (hb.crossTime_flow hφ (hR p hp h0).2 (-t)).1
      rwa [← ht, hφ.neg_apply] at h
    have e : φ (-Real.log ‖squash (fillNormal p)‖) y = d (fillBox p) := by
      rw [fillBox_eq_boxFlow h0]
      exact hd.flow_eq _ (boxSide_mem_boxDomain (Complex.arg p.1, fillNormal p)) _
        (by rw [boxSide, ← fillBox_eq_boxFlow h0]; exact fillBox_mem p)
    refine ⟨e ▸ (hb.crossTime_flow hφ hy _).1, ?_⟩
    rw [hΞ]
    simp only [if_neg h0]
    rw [← ht, ← e, crossPoint_flow hb hφ hy, crossPoint_flow hb hφ hy]
  have hΦat : ∀ q ∈ slideDomain, ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ Φ q := fun q hq =>
    hΦs.contMDiffAt (hsd.mem_nhds hq)
  have hout : ∀ {p : ℂ × ℝ}, p.1 ≠ 0 → Ξ =ᶠ[𝓝 p] fun q => crossPoint φ b (Φ (fillMap q)) :=
    fun {p} h0 => (continuous_fst.continuousAt.eventually_ne h0).mono fun q hq => if_neg hq
  have hin : ∀ {p : ℂ × ℝ}, p ∈ crossingDomain → p.1 = 0 →
      Ξ =ᶠ[𝓝 p] fun q => crossPoint φ b (d (fillBox q)) := fun {p} hp h0 => by
    filter_upwards [hcd.mem_nhds hp, (continuous_fst.norm.tendsto p).eventually
      (eventually_lt_nhds (show ‖p.1‖ < 1 / 2 by simp [h0]))] with q hq hq'
    exact (hnear q hq hq').2
  have hbox : ∀ p, ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ (fun q => d (fillBox q)) p := fun p =>
    (hd.isLocalDiffeomorphAt _ (fillBox_mem p)).contMDiffAt.comp p
      contDiff_fillBox.contMDiff.contMDiffAt
  have hsm : ∀ p ∈ crossingDomain, ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ Ξ p := fun p hp => by
    rcases eq_or_ne p.1 0 with h0 | h0
    · exact ((contMDiffAt_crossPoint hb hφ (haxis h0).1).comp (f := fun q => d (fillBox q)) p
        (hbox p)).congr_of_eventuallyEq (hin hp h0)
    · exact ((contMDiffAt_crossPoint hb hφ (hR p hp h0).2).comp (f := fun q => Φ (fillMap q)) p
        ((hΦat _ (hR p hp h0).1).comp p (contDiffAt_fillMap h0).contMDiffAt)).congr_of_eventuallyEq
          (hout h0)
  refine ⟨Ξ, fun p hp => (hsm p hp).contMDiffWithinAt, ?_, ?_, ?_, ?_, ?_⟩
  · -- injective
    intro p hp p' hp' heq
    rcases eq_or_ne p.1 0 with h0 | h0 <;> rcases eq_or_ne p'.1 0 with h0' | h0' <;>
      simp only [hΞ, h0, h0', if_true, if_false] at heq
    · obtain ⟨t, ht⟩ := (crossPoint_eq_iff hb hφ (haxis h0).1).1 ⟨(haxis h0').1, heq⟩
      rw [hfill0 h0, hfill0 h0'] at ht
      obtain ⟨-, hv⟩ := box_core_eq hφ.reverse (isFlowBox_swap hd) (norm_fillBox p).2
        (norm_fillBox p').2 (t := -t) (by simpa using ht)
      obtain ⟨K, -, hK⟩ := exists_fillBox_leftInverse p
      rw [← hK p 0, ← hK p' 0, hfill0 h0, hfill0 h0', hv]
    · obtain ⟨t, ht⟩ := (crossPoint_eq_iff hb hφ (haxis h0).1).1 ⟨(hR p' hp' h0').2, heq⟩
      exact absurd ⟨t, by rw [ht]; exact hΦl (hR p' hp' h0').1⟩ (haxis h0).2
    · obtain ⟨t, ht⟩ := (crossPoint_eq_iff hb hφ (haxis h0').1).1 ⟨(hR p hp h0).2, heq.symm⟩
      exact absurd ⟨t, by rw [ht]; exact hΦl (hR p hp h0).1⟩ (haxis h0').2
    · exact injOn_fillMap h0 h0' (hΦi (hR p hp h0).1 (hR p' hp' h0').1
        (eq_of_crossPoint_eq hN (hΦl (hR p hp h0).1) (hΦl (hR p' hp' h0').1) heq))
  · -- immersed
    intro p hp
    have hΞd : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 4) Ξ p := (hsm p hp).mdifferentiableAt (by simp)
    rcases eq_or_ne p.1 0 with h0 | h0
    · obtain ⟨K, hKd, hK⟩ := exists_fillBox_leftInverse p
      have hl := hd.isLocalDiffeomorphAt _ (fillBox_mem p)
      set τ₀ := IsFlowCut.crossTime φ b (d (fillBox p)) with hτ₀
      have hat : φ τ₀ (Ξ p) = d (fillBox p) := by
        rw [(hin hp h0).eq_of_nhds, crossPoint, ← hτ₀, hφ.apply_neg]
      set Λ : M → ℂ × ℝ := K ∘ hl.localInverse ∘ φ τ₀ with hΛ
      have hinv : hl.localInverse (d (fillBox p)) = fillBox p :=
        hl.localInverse_eventuallyEq_left.eq_of_nhds
      have hΛd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ × ℝ) Λ (Ξ p) := by
        have h1 : MDifferentiableAt (𝓡 4) (𝓡 4) (φ τ₀) (Ξ p) :=
          (hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
            (n := ∞) (by simp)
        have h2 : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ × ℂ) hl.localInverse (φ τ₀ (Ξ p)) := by
          rw [hat]
          exact hl.localInverse_mdifferentiableAt (by simp)
        have h3 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℝ) K
            ((hl.localInverse ∘ φ τ₀) (Ξ p)) := by
          rw [comp_apply, hat, hinv]
          exact hKd.mdifferentiableAt
        exact h3.comp (Ξ p) (h2.comp (Ξ p) h1)
      have hct : ContinuousAt (fun q => IsFlowCut.crossTime φ b (d (fillBox q))) p :=
        ((hb.contMDiffAt_crossTime hφ (haxis h0).1).2.comp (f := fun q => d (fillBox q)) p
          (hbox p)).continuousAt
      have hmove : ContinuousAt (fun q => boxFlow
          (τ₀ - IsFlowCut.crossTime φ b (d (fillBox q))) (fillBox q)) p := by
        simp only [boxFlow_apply]
        have hG := contDiff_fillBox.continuous.continuousAt (x := p)
        exact ((((continuousAt_const.sub hct).neg).rexp).smul hG.fst).prodMk
          (((continuousAt_const.sub hct).rexp).smul hG.snd)
      have hb0 : boxFlow (τ₀ - IsFlowCut.crossTime φ b (d (fillBox p))) (fillBox p) =
          fillBox p := by simp [hτ₀]
      have heq : Λ ∘ Ξ =ᶠ[𝓝 p] id := by
        filter_upwards [hin hp h0,
          hmove.tendsto.eventually
            (isOpen_boxDomain.eventually_mem (by rw [hb0]; exact fillBox_mem p)),
          hmove.tendsto.eventually ((congrArg 𝓝 hb0).le hl.localInverse_eventuallyEq_left)]
          with q hq hm hq'
        simp only [hΛ, comp_apply, hq, crossPoint]
        rw [← hφ.map_add, ← sub_eq_add_neg, hd.flow_eq _ (fillBox_mem q) _ hm]
        exact (congrArg K (show _ = _ from hq')).trans (hK q _)
      have h1 : Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (Λ ∘ Ξ) p) := by
        rw [heq.mfderiv_eq, mfderiv_id]
        exact injective_id
      rw [mfderiv_comp p hΛd hΞd, ContinuousLinearMap.coe_comp] at h1
      exact h1.of_comp
    · obtain ⟨hRs, hRc⟩ := hR p hp h0
      have hcr : Ξ p ∈ IsFlowCut.crossed φ N.cut := by
        rw [(hout h0).eq_of_nhds]
        exact (crossPoint_crossPoint hN.isFlowCut hφ (hΦl hRs)).1
      have heq : crossPoint φ N.cut ∘ Ξ =ᶠ[𝓝 p] fun q => Φ (fillMap q) := by
        filter_upwards [hout h0, hcd.mem_nhds hp,
          continuous_fst.continuousAt.eventually_ne h0] with q hq hqd hq0
        rw [comp_apply, hq]
        exact (crossPoint_crossPoint hN.isFlowCut hφ (hΦl (hR q hqd hq0).1)).2
      have h1 : Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) (fun q => Φ (fillMap q)) p) := by
        show Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) (Φ ∘ fillMap) p)
        rw [mfderiv_comp p ((hΦat _ hRs).mdifferentiableAt (by simp))
          ((contDiffAt_fillMap h0).contMDiffAt.mdifferentiableAt (n := ∞) (by simp)),
          mfderiv_eq_fderiv]
        exact (hΦd _ hRs).comp (injective_fderiv_fillMap h0)
      rw [← heq.mfderiv_eq, mfderiv_comp p
        ((contMDiffAt_crossPoint hN.isFlowCut hφ hcr).mdifferentiableAt (by simp)) hΞd] at h1
      exact fun u v huv => h1 (congrArg (mfderiv (𝓡 4) (𝓡 4) (crossPoint φ N.cut) (Ξ p)) huv)
  · intro p hp
    rcases eq_or_ne p.1 0 with h0 | h0 <;> simp only [hΞ, h0, if_true, if_false, mem_ofPred_eq]
    exacts [apply_crossPoint (haxis h0).1, apply_crossPoint (hR p hp h0).2]
  · intro p _ h2
    have h0 : p.1 ≠ 0 := norm_pos_iff.1 (by linarith)
    simp only [hΞ, h0, if_false, fillMap_of_two_le h2]
  · intro p hp x hx hxc heq
    rcases eq_or_ne p.1 0 with h0 | h0 <;> simp only [hΞ, h0, if_true, if_false] at heq
    · obtain ⟨t, ht⟩ := (crossPoint_eq_iff hb hφ (haxis h0).1).1 ⟨hxc, heq.symm⟩
      exact absurd ⟨t, by rw [ht]; exact hx⟩ (haxis h0).2
    · exact ⟨_, (hR p hp h0).1,
        (eq_of_crossPoint_eq hN hx (hΦl (hR p hp h0).1) heq).symm⟩

end HandleCalculus

end
