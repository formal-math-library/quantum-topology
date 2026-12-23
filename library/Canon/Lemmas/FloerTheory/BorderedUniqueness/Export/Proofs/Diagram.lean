/-
The bordered diagram in a manifold represented by an analytic diagram of the torus.
-/
import Canon.Lemmas.BorderedFloer.ClosedDiagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.CodeTransport
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Proofs.CutPiece
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Proofs.Discs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Proofs.Loop
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Hex.TorusParametrisation
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Lemmas.Surface.DiscType

/-!
# The diagram of a represented manifold

A manifold represented by an analytic diagram of the torus has a bordered diagram of the same
genus with the same code: the closed surface pushed into the interior, the pushed discs of the
circles, and the annuli over the axes.  So the type D structure of a nice such code is its `CFD`.

## Main results

* `FloerTheory.BorderedUniqueness.exists_isBorderedDiagram`: **the diagram with the code**.
* `FloerTheory.BorderedUniqueness.isCFD_of_represents`: the invariant.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Function Filter HeegaardFloer BorderedFloer BorderedFloer.Gluing
  BorderedFloer.AnalyticDiagramTest BorderedFloer.PointedMatchedCircle

noncomputable section

namespace FloerTheory.BorderedUniqueness

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {H : AnalyticBorderedDiagram torusCircle}
  {o : Manifold.Orientation (𝓡∂ 3) M} {bd : Set M} {φ : ℝ × ℝ → M}

/-- The β-circles do not separate the filled surface. -/
theorem isConnected_compl_betaSet (H : AnalyticBorderedDiagram torusCircle) :
    IsConnected H.betaSetᶜ := by
  have hb : H.puncture ∉ H.betaSet := fun hm => by
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 hm
    exact beta_notMem H j u (hu.symm ▸ H.endChart_spec.1)
  have hsub : ({H.puncture} ∪ H.betaSet)ᶜ ⊆ H.betaSetᶜ := compl_subset_compl.2 subset_union_right
  refine H.connected.2.subset_closure hsub fun x hx => ?_
  rcases eq_or_ne x H.puncture with rfl | hne
  swap
  · exact subset_closure fun hm => hm.elim hne hx
  have hc : Tendsto (fun r : ℝ => chartPolar H r 0) (𝓝[>] 0) (𝓝 H.puncture) := by
    have h0 : H.endChart.symm 0 = H.puncture := by
      rw [← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]
    have h1 : ContinuousAt H.endChart.symm 0 :=
      H.endChart.continuousAt_symm (mem_endChart_target H (by simp))
    rw [← h0]
    refine h1.tendsto.comp ?_
    have h2 : Continuous fun r : ℝ => (r : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by
      fun_prop
    simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with r hr
  rintro (hm | hm)
  · exact lt_irrefl r ((chartPolar_mem_ball_iff H ⟨hr.1.le, hr.2⟩ hr.2.le).1
      ((mem_singleton_iff.1 hm).symm ▸ puncture_mem H hr.1))
  · obtain ⟨j, u, hu⟩ := mem_iUnion.1 hm
    exact beta_notMem H j u (hu.symm ▸ H.endChart.map_target
      (mem_endChart_target H ((norm_polar hr.1.le).trans_lt hr.2)))

variable {ψ : torusCircle.Surface → M} {e : H.Surface → M} {Hα Hβ : Set M} {turn : ℝ → ℝ}
  {Κ : torusCircle.Surface × ℝ → M} {h : M → M}

/-- The pushed second body is a handlebody in which the upper circles bound discs. -/
private theorem exists_upperBody (hE : IsExportSetting H o φ ψ e Hα Hβ turn Κ h)
    {f : H.Surface → M} (hf : Topology.IsEmbedding f)
    (hfr : range f = e '' {H.puncture}ᶜ ∪ ψ '' Surface.markedDisc torusCircle)
    (hfo : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), f x = e x) {G : E3 → M}
    {d : (Fin H.genus ⊕ Empty) × Bool → E2 → E3}
    (hG : IsBallCut Hβ (e '' {H.puncture}ᶜ ∪ ψ '' Surface.markedDisc torusCircle)
      (betaCurve H e) G d) :
    (∃ Ψ : pushedUpper h Hβ ≃ₜ Manifold3.handlebody (H.alphaCount + 1), ∀ x : pushedUpper h Hβ,
      (x : M) ∈ pushedLower h Κ Hα ↔
        (Ψ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody (H.alphaCount + 1))) ∧
    ∀ j, ∃ F : closedBall (0 : ℂ) 1 → M, Topology.IsEmbedding F ∧ range F ⊆ pushedUpper h Hβ ∧
      (∀ z, F z ∈ pushedLower h Κ Hα ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle),
        (z : ℂ) = u → F z = h (f (upperCircles H j u)) := by
  have hfb : ∀ j, f ∘ H.beta j = e ∘ H.beta j := fun j => funext fun u =>
    hfo _ (notMem_disc H (beta_notMem H j u) (ball_subset_ball (by norm_num)))
  have hc : ∀ j, betaCurve H e (.inl j) = f '' range (H.beta j) := fun j => by
    rw [← range_comp, hfb, range_comp]; rfl
  have hβe : ∀ j, Topology.IsEmbedding (H.beta j) := fun j => (H.circle_spec.1 j).1.isEmbedding
  set Fs : Set M := e '' {H.puncture}ᶜ ∪ ψ '' Surface.markedDisc torusCircle with hFs
  have hU : (⋃ i, betaCurve H e i) = f '' H.betaSet := by
    rw [iUnion_sum, show (⋃ x : Empty, betaCurve H e (.inr x)) = ∅ from iUnion_of_empty _,
      union_empty]
    simp only [hc, AnalyticBorderedDiagram.betaSet, image_iUnion]
  have hk : IsConnected (Fs \ ⋃ i, betaCurve H e i) := by
    rw [hU, ← hfr, ← image_univ, ← image_sdiff hf.injective, ← compl_eq_univ_sdiff]
    exact (isConnected_compl_betaSet H).image f hf.continuous.continuousOn
  have htype : Surface.IsOfType Fs (H.alphaCount + 1) 0 0 := by
    obtain ⟨Φ⟩ := H.genus_spec
    rw [add_comm]
    exact (Manifold3.isOfType_frontier_handlebody _).of_homeomorph
      (Φ.symm.trans (hf.toHomeomorph.trans (Homeomorph.setCongr hfr)))
  obtain ⟨Φ, hΦ⟩ := hG.exists_homeomorph_handlebody
    ((finCongr (add_comm H.alphaCount 1)).trans (Equiv.sumEmpty _ Empty).symm)
    (hfr ▸ (isCompact_range hf.continuous).isClosed) htype
    (by
      rintro (j | j)
      · refine ⟨fun u => ⟨f (H.beta j u), hfr.le (mem_range_self _)⟩,
          Topology.IsEmbedding.subtypeVal.of_comp_iff.1 (hf.comp (hβe j)), ?_⟩
        ext ⟨x, hx⟩
        simp [hc, Subtype.ext_iff]
      · exact j.elim)
    (by
      rintro (i | i) (j | j) hij
      · show Disjoint _ _
        rw [hc, hc, disjoint_image_iff hf.injective]
        exact H.circle_spec.2.2.1 fun he => hij (congrArg _ he)
      all_goals first | exact i.elim | exact j.elim)
    hk
  refine ⟨hE.exists_homeomorph_upper Φ fun y => ?_, fun j => ?_⟩
  · have hsub : (range fun t => ψ (Surface.markedCircle torusCircle t)) ⊆
        ψ '' Surface.markedDisc torusCircle :=
      range_subset_iff.2 fun t => mem_image_of_mem ψ (markedCircle_mem t).1
    rw [← hΦ y, union_assoc, union_eq_right.2 hsub]
  obtain ⟨F, hF, hFU, hFs', hFb⟩ := hG.exists_disc_of_circle (i := .inl (j.cast (add_comm _ _)))
    (hf.comp (hβe (j.cast (add_comm _ _)))) (by rw [range_comp, hc])
  refine ⟨h ∘ F, hE.push.isEmbedding.comp hF, by rw [range_comp]; exact image_mono hFU,
    fun z => ?_, fun z u hzu => congrArg h (hFb z u hzu)⟩
  rw [Function.comp_apply, hE.apply_mem_lower_iff, ← hFs']
  have hz := hFU (mem_range_self z)
  constructor
  · rintro (hα | ⟨x, hx⟩)
    · exact (hE.mem_both_iff.1 ⟨hα, hz⟩).imp id (image_mono (range_subset_iff.2 fun t =>
        (markedCircle_mem t).1) ·)
    · exact .inr ⟨x, hE.boundary_mem_upper_iff.1 (hx.symm ▸ hz), hx⟩
  · rintro (hx | ⟨x, -, hx⟩)
    · exact .inl (hE.mem_both_iff.2 (.inl hx)).1
    · exact .inr ⟨x, hx⟩

variable [CompactSpace M]

/-- **A represented manifold has a bordered diagram with the code of its analytic diagram.** -/
theorem exists_isBorderedDiagram (hφ : IsBorderedStructure bd φ)
    (hH : H.Represents o (torusParametrisation φ)) {γ : Fin 2 → Circle → H.Surface}
    (hγ : IsLoopPair H γ) {m : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {low : Fin m → Fin H.alphaCount ⊕ Fin 2} {up : Fin m → Fin (H.alphaCount + 1)}
    {P : Finset (Fin m × ZMod 4)}
    (hcode : IsBorderedCode univ H.alpha (upperCircles H) γ p₀ edge low up P) :
    ∃ (C U : Set M) (a : Fin H.alphaCount → Circle → M)
      (b : Fin (H.alphaCount + 1) → Circle → M) (l : Fin 2 → Circle → M),
      IsBorderedDiagramOf bd φ H.alphaCount C U a b l ∧
        IsBorderedCode (C ∩ U) a b l p₀ edge low up P ∧
        (IsNiceBorderedDiagram univ H.alpha (upperCircles H) γ →
          IsNiceBorderedDiagram (C ∩ U) a b l) := by
  classical
  set ψ := torusParametrisation φ
  have hψ : Topology.IsEmbedding ψ := isEmbedding_torusParametrisation hφ
  have hψr : range ψ = bd := range_torusParametrisation hφ
  have hT : IsTorusPair φ ψ :=
    ⟨hφ.apply_eq_iff, torusParametrisation_mk hφ, hψ.injective⟩
  obtain ⟨κ, ed, hk1, hk2, hk3, hk4⟩ := exists_outsideSeamDisc torusCircle
  obtain ⟨μ, hm1, hm2, hm3⟩ := exists_markedSeamDisc torusCircle
  have hκ : IsOutsideDisc torusCircle κ ed := ⟨hk1, hk2, hk3, hk4⟩
  obtain ⟨e, Hα, Hβ, turn, hP, ⟨G, d, lift, hG, hl⟩, G', d', -, hG', -⟩ :=
    exists_isCutPiece hH hκ (μ := μ) ⟨hm1, hm2, hm3⟩
  obtain ⟨Κ, h, hp⟩ := exists_isPush (n := 2) hψ hP.bordered.isEmbedding_boundary.2
  have hE : IsExportSetting H o φ ψ e Hα Hβ turn Κ h :=
    ⟨hP, hT, hφ.continuous, hφ.range_eq.trans hψr.symm, hp⟩
  obtain ⟨f, hf, hfr, hfo, hfd, hfn⟩ := exists_closedEmbedding hP
  set E : H.Surface → M := h ∘ f with hEdef
  have hEe : Topology.IsEmbedding E := hp.isEmbedding.comp hf
  have hS : range E = pushedLower h Κ Hα ∩ pushedUpper h Hβ := by
    rw [hE.inter_eq, hEdef, range_comp, hfr]
  obtain ⟨hupper, hbound⟩ := exists_upperBody hE hf hfr hfo hG'
  -- the discs
  choose Df hDf hDfr hDfU hDfF hDfc using fun i => exists_faceDisc hG i
  have hαe : ∀ i, Topology.IsEmbedding (H.alpha i) := fun i => (H.circle_spec.2.1 i).1.isEmbedding
  have hαp : ∀ i u, H.alpha i u ≠ H.puncture := fun i u he =>
    alpha_notMem H i u (he.symm ▸ H.endChart_spec.1)
  have hfa : ∀ i, f ∘ H.alpha i = e ∘ H.alpha i := fun i => funext fun u =>
    hfo _ (notMem_disc H (alpha_notMem H i u) (ball_subset_ball (by norm_num)))
  choose ρ hρn hρb using fun i => exists_rimChange (hDf (.inl i)) (γ := f ∘ H.alpha i)
    (hf.comp (hαe i)) (by rw [hDfc, hfa, range_comp]; rfl)
  have hfaces : ∀ i i', i ≠ i' → Disjoint (range (Df i)) (range (Df i')) := fun i i' hne => by
    rw [hDfr, hDfr, disjoint_left]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, he⟩
    rcases hG.eq_or_of_apply_eq (hG.disc_mem_closedBall _ hw) (hG.disc_mem_closedBall _ hz) he with
      e' | ⟨j, b, v, hv, e1, e2⟩
    · exact hne (congrArg Prod.fst (hG.disc_injective hw hz e').1).symm
    · exact hne ((congrArg Prod.fst (hG.disc_injective hz hv e2).1).trans
        (congrArg Prod.fst (hG.disc_injective hw hv e1).1).symm)
  have hfaceTop : ∀ i z x t, t ∈ Icc (0 : ℝ) 1 → h (Df i z) = Κ (x, t) →
      ψ x ∈ alphaCurve H e ψ i := fun i z x t ht he => by
    obtain ⟨-, hx⟩ := (hp.apply_eq_layer_iff ht).1 he
    have hxα : ψ x ∈ Hα := hx ▸ hDfU i (mem_range_self z)
    have hn := (hDfF i z).1 (hx.symm ▸ .inr (mem_image_of_mem ψ (hE.boundary_mem_lower_iff.1 hxα)))
    rw [← hDfc i, ← hx]
    exact mem_image_of_mem _ hn
  -- the annuli
  choose A hA hAr hAC hAU hAbd hAtop hAbot hAform hAseg using fun s =>
    hE.exists_annulus s (hDf (.inr s)) (hDfU (.inr s)) (hDfF (.inr s)) (hDfc (.inr s))
  let a : Fin H.alphaCount → Circle → M := fun i u => E (H.alpha i u)
  let b : Fin (H.alphaCount + 1) → Circle → M := fun j u => E (upperCircles H j u)
  let l : Fin 2 → Circle → M := fun s u => A s (u, ⟨0, left_mem_Icc.2 zero_le_one⟩)
  have hl_r : ∀ s, range (l s) = E '' range (γ s) := fun s => by
    rw [(hγ s).2.1, hEdef, image_comp, hE.image_arc hfo hfd hfn s]
    exact hAbot s
  have hdiam0 : (0 : ℝ) ∈ diameterTimes := .inl ⟨le_rfl, by norm_num⟩
  have hl1 : ∀ s, l s 1 = E H.puncture := fun s => by
    have := hAform s 0 hdiam0
    rw [mul_zero, Circle.exp_zero] at this
    exact this.trans (congrArg h (hE.apply_puncture hfd s).symm)
  have hgerm : ∀ s, ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ t' ∈ Ioo 0 ε,
      l s (Circle.exp (2 * π * -t)) = E (γ s (Circle.exp (2 * π * -t'))) := fun s ε hε => by
    filter_upwards [hE.eventually_loop_eq hfd hγ s hε, self_mem_nhdsWithin] with t ⟨ht, t', ht', he⟩
      (ht0 : 0 < t)
    refine ⟨t', ht', ?_⟩
    have hd : 1 - t ∈ diameterTimes := .inr ⟨by linarith, by linarith⟩
    have := hAform s _ hd
    rw [mul_sub, mul_one, sub_eq_neg_add, Circle.exp_add_two_pi, ← mul_neg] at this
    exact this.trans (congrArg h he)
  obtain ⟨pt, ch, w, hat⟩ := hcode
  have hat' := isBorderedCodeAt_embedding hEe hS (a' := a) (b' := b) (l' := l)
    (fun i => range_comp E (H.alpha i)) (fun j => range_comp E (upperCircles H j)) hl_r
    ((hl1 0).trans (congrArg E (hγ 0).2.2.1.symm)) hgerm hat
  refine ⟨pushedLower h Κ Hα, pushedUpper h Hβ, a, b, l, ?_, ⟨_, _, _, hat'⟩,
    isNiceBorderedDiagram_embedding hEe hS (fun i => range_comp E (H.alpha i))
      (fun j => range_comp E (upperCircles H j)) hl_r
      ((hl1 0).trans (congrArg E (hγ 0).2.2.1.symm)) hgerm⟩
  have hbd : bd = range ψ := hψr.symm
  have hl_arc : ∀ s, range (l s) = E '' range (H.arc s) := fun s => by rw [hl_r, (hγ s).2.1]
  have hEsub : ∀ x, E x ∈ pushedLower h Κ Hα ∩ pushedUpper h Hβ := fun x =>
    hS.le (mem_range_self x)
  refine .of_curves hφ hE.union_eq_univ hE.isClosed_lower hupper (hbd ▸ hE.disjoint_upper)
    (fun j => ⟨hEe.comp (H.circle_spec.1 _).1.isEmbedding, range_subset_iff.2 fun u => hEsub _⟩)
    (fun j j' hj => ?_) hbound ?_
    ⟨fun i => ⟨hEe.comp (hαe i), range_subset_iff.2 fun u => hEsub _⟩, fun s => ⟨?_, ?_⟩⟩
    ?_ ?_ (transverse_of_isBorderedCodeAt hat') ?_
  · simp only [b, ← comp_def, range_comp, disjoint_image_iff hEe.injective]
    exact H.circle_spec.2.2.1 fun he => hj (Fin.cast_injective _ he)
  · have hb' : (⋃ j, range (b j)) = E '' H.betaSet := by
      rw [← iUnion_range_upperCircles, image_iUnion]
      exact iUnion_congr fun j => range_comp E _
    rw [hb', ← hS, ← image_univ, ← image_sdiff hEe.injective, ← compl_eq_univ_sdiff]
    exact (isConnected_compl_betaSet H).image E hEe.continuous.continuousOn
  · exact (((hA s).continuous.comp (continuous_id.prodMk continuous_const)).isClosedEmbedding
      fun u v he => congrArg Prod.fst ((hA s).injective he)).isEmbedding
  · rw [hl_r s, ← hS]
    exact image_subset_range _ _
  · simp only [hl_arc, hl1, a, ← comp_def, range_comp, disjoint_image_iff hEe.injective]
    refine ⟨fun i i' hi => H.circle_spec.2.2.2 hi,
      fun i s => ((H.arc_spec.1 s).2.2.2 i).symm, ?_, trivial⟩
    rw [← image_inter hEe.injective, H.arc_spec.2 0 1 (by decide), image_singleton]
  · refine ⟨fun i z => h (Df (.inl i) (ρ i z)), A, fun i => ⟨?_, ?_, ?_, fun z => ?_,
      fun z u hzu => congrArg h (hρb i z u hzu)⟩, fun i i' hi => ?_, fun i s => ?_,
      fun s => ⟨hA s, hAC s, hAU s, fun u r => hbd ▸ hAbd s u r, fun u => rfl, hAtop s⟩,
      fun x y => ?_, ?_⟩
    · exact hp.isEmbedding.comp ((hDf _).comp (ρ i).isEmbedding)
    · exact range_subset_iff.2 fun z => hE.apply_mem_lower_iff.2
        (.inl (hDfU _ (mem_range_self _)))
    · rw [hbd, disjoint_left]
      rintro _ ⟨z, rfl⟩
      exact hE.apply_notMem_boundary _
    · rw [hE.apply_mem_upper_iff, ← hρn i z, ← hDfF]
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · exact (hE.mem_both_iff.1 ⟨hDfU _ (mem_range_self _), hm⟩).imp id
          (image_mono (range_subset_iff.2 fun t => (markedCircle_mem t).2) ·)
      · have hn := (hDfF _ _).1 hm
        obtain ⟨x, ⟨u, rfl⟩, hx⟩ := (hDfc (.inl i)).le (mem_image_of_mem _ hn)
        exact (hE.mem_both_iff.2 (.inl ⟨_, hαp i u, hx⟩)).2
    · simp only [← comp_def, range_comp]
      exact disjoint_image_of_injective hp.isEmbedding.injective ((hfaces _ _ fun he =>
        hi (Sum.inl_injective he)).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _))
    · rw [disjoint_left]
      rintro _ ⟨z, rfl⟩ hm
      rw [hAr] at hm
      rcases hm with ⟨y, hy, he⟩ | ⟨⟨x, t⟩, ⟨-, ht⟩, he⟩
      · exact disjoint_left.1 (hfaces (.inr s) (.inl i) Sum.inr_ne_inl) hy
          (hp.isEmbedding.injective he ▸ mem_range_self _)
      · obtain ⟨c, hc, hce⟩ := hfaceTop _ _ x t ht he.symm
        obtain ⟨u, rfl⟩ := hc
        exact hE.piece.ne_boundary (hαp i u) x hce
    · obtain ⟨z₀, hz₀⟩ : φ (axisPoint 0 0) ∈ range ψ := hE.range_eq ▸ mem_range_self _
      have hz₁ : ψ z₀ = φ (axisPoint 1 0) := hz₀.trans (by simp [axisPoint])
      constructor
      · intro he
        -- a common point lies over the crossing of the axes
        have hseg : ∃ t ∈ Icc (0 : ℝ) 1, A 0 x = Κ (z₀, t) := by
          have hboth : ∀ {z}, z ∈ axisSet φ ψ 0 → z ∈ axisSet φ ψ 1 → z = z₀ := by
            rintro z ⟨t, ht⟩ ⟨t', ht'⟩
            rw [hT.axis_fract] at ht ht'
            obtain ⟨h1, h2 | h2⟩ := (hT.axis_eq_iff ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
              ⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩).1 (ht.symm.trans ht')
            · rw [h2] at ht
              exact hψ.injective (ht.trans hz₀.symm)
            · exact absurd h2 (by decide)
          have hcore : ∀ s z x t, t ∈ Icc (0 : ℝ) 1 → h (Df (.inr s) z) = Κ (x, t) →
              x ∈ axisSet φ ψ s := fun s z x t ht he => by
            rcases hfaceTop _ _ x t ht he with ⟨c, hc, hce⟩ | ⟨c, hc, hce⟩
            · exact absurd hce (hE.piece.ne_boundary hc.2 x)
            · exact hψ.injective hce ▸ (hE.core_subset hc).1
          have h0 := (hAr 0).le (mem_range_self x)
          have h1 := (hAr 1).le (mem_range_self y)
          rw [← he] at h1
          rcases h0 with ⟨_, ⟨z, rfl⟩, h0⟩ | ⟨⟨z, t⟩, ⟨hz, ht⟩, h0⟩ <;>
            rcases h1 with ⟨_, ⟨z', rfl⟩, h1⟩ | ⟨⟨z', t'⟩, ⟨hz', ht'⟩, h1⟩
          · exact absurd (hp.isEmbedding.injective (h0.trans h1.symm) ▸ mem_range_self z)
              (disjoint_right.1 (hfaces (.inr 0) (.inr 1) (by simp)) (mem_range_self z'))
          · exact ⟨t', ht', h1.symm.trans
              (by rw [hboth (hcore 0 z z' t' ht' (h0.trans h1.symm)) hz'])⟩
          · have e0 : z = z₀ := hboth hz (hcore 1 z' z t ht (h1.trans h0.symm))
            exact ⟨t, ht, h0.symm.trans (by rw [e0])⟩
          · have := (Prod.mk.inj (hp.injOn_layer (mk_mem_prod (mem_univ z) ht)
              (mk_mem_prod (mem_univ z') ht') (h0.trans h1.symm))).1
            have e0 : z = z₀ := hboth hz (this ▸ hz')
            exact ⟨t, ht, h0.symm.trans (by rw [e0])⟩
        obtain ⟨t, ht, hx⟩ := hseg
        have hr : (1 - t : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have e0 : A 0 x = A 0 (1, ⟨1 - t, hr⟩) := by
          rw [hx, hAseg 0 z₀ _ hz₀, sub_sub_cancel]
        have e1 : A 1 y = A 1 (1, ⟨1 - t, hr⟩) := by
          rw [← he, hx, hAseg 1 z₀ _ hz₁, sub_sub_cancel]
        rw [(hA 0).injective e0, (hA 1).injective e1]
        exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨hx, hy, hr⟩
        obtain ⟨u, r⟩ := x
        obtain ⟨v, r'⟩ := y
        obtain rfl : u = 1 := hx
        obtain rfl : v = 1 := hy
        obtain rfl : r = r' := hr
        rw [hAseg 0 z₀ r hz₀, hAseg 1 z₀ r hz₁]
    · have hDr : ∀ i, range (fun z => h (Df (.inl i) (ρ i z))) =
          h '' (G '' (d (.inl i, true) '' closedBall 0 1)) := fun i => by
        rw [← hDfr, ← (ρ i).surjective.range_comp (Df (.inl i)), ← range_comp]
        rfl
      obtain ⟨Φ⟩ := hE.nonempty_homeomorph_cut hκ hG hl
      refine ⟨(Homeomorph.setCongr ?_).trans Φ⟩
      simp only [hDr, hAr, hDfr, hbd]
  · have ha' : (⋃ i, range (a i)) ∪ ⋃ s, range (l s) =
        E '' ((⋃ i, range (H.alpha i)) ∪ ⋃ s, range (H.arc s)) := by
      rw [image_union, image_iUnion, image_iUnion]
      exact congrArg₂ _ (iUnion_congr fun i => range_comp E _) (iUnion_congr hl_arc)
    have hp : H.puncture ∈ range (H.arc 0) := inter_subset_left
      ((H.arc_spec.2 0 1 (by decide)).symm ▸ mem_singleton H.puncture)
    have hc := H.connected.1
    rw [union_assoc, union_eq_right.2 (singleton_subset_iff.2 (.inr (mem_iUnion.2 ⟨0, hp⟩)))] at hc
    rw [ha', ← hS, ← image_univ, ← image_sdiff hEe.injective, ← compl_eq_univ_sdiff]
    exact hc.image E hEe.continuous.continuousOn

/-- **The type D structure of a nice code of a representing diagram is the invariant.** -/
theorem isCFD_of_represents (hφ : IsBorderedStructure bd φ)
    (hH : H.Represents o (torusParametrisation φ)) {γ : Fin 2 → Circle → H.Surface}
    (hγ : IsLoopPair H γ) {m : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {low : Fin m → Fin H.alphaCount ⊕ Fin 2} {up : Fin m → Fin (H.alphaCount + 1)}
    {P : Finset (Fin m × ZMod 4)}
    (hcode : IsBorderedCode univ H.alpha (upperCircles H) γ p₀ edge low up P)
    (hnice : IsNiceBorderedDiagram univ H.alpha (upperCircles H) γ)
    {T : Type*} [Fintype T] [DecidableEq T] (N : TypeD T)
    (N' : TypeD {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x})
    (hidem : ∀ x, N'.idem x = generatorIdem low x.1)
    (hδ : N'.δ = typeDMatrix p₀ edge low up P) (hN : N.IsHomotopyEquivalent N') :
    IsCFD bd φ N := by
  obtain ⟨C, U, a, b, l, hd, hc, hn⟩ := exists_isBorderedDiagram hφ hH hγ hcode
  exact ⟨hφ, H.alphaCount, C, U, a, b, l, m, p₀, edge, low, up, P, N', hd, hn hnice, hc, hidem,
    hδ, hN⟩

end FloerTheory.BorderedUniqueness

end
