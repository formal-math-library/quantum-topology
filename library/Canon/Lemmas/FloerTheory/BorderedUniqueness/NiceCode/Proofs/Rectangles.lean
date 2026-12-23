/-
Diagrams nice through a code are nice.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.EndCoordinates
import Canon.Lemmas.FloerTheory.BorderedUniqueness.NiceCode.Proofs.Existence
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Stabilised.Surface

/-!
# Nice diagrams from nice codes

An analytic diagram of the torus whose bordered diagram is nice is nice: off the basepoint a
region with a corner at the puncture is a disc containing one sector of the chart there, so it has
coordinates of a rectangle that are polar near the puncture, and the other regions miss the chart
and are bigons and squares.

## Main results

* `FloerTheory.BorderedUniqueness.hasSmallFaces_of_isNiceBorderedDiagram`: every code of a nice
  diagram has small faces.
* `FloerTheory.BorderedUniqueness.isNiceBordered_of_isNiceBorderedDiagram`: the diagram is nice.
* `FloerTheory.BorderedUniqueness.isNiceBorderedDiagram_iff_isNiceBordered`: the two notions agree.
-/

open Set Filter Topology Metric HeegaardFloer BorderedFloer BorderedFloer.AnalyticDiagramTest
  BorderedFloer.Gluing
open FloerAnalysis FloerAnalysis.Cells
open scoped Real ComplexConjugate Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {H : AnalyticBorderedDiagram torusCircle} {γ : Fin 2 → Circle → H.Surface}

/-- Every code of a nice diagram has small faces. -/
theorem hasSmallFaces_of_isNiceBorderedDiagram (hγ : IsLoopPair H γ) {m : ℕ} {p₀ : Fin m}
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin H.alphaCount ⊕ Fin 2}
    {up : Fin m → Fin (H.alphaCount + 1)} {P : Finset (Fin m × ZMod 4)}
    (hc : IsBorderedCode univ H.alpha (upperCircles H) γ p₀ edge low up P)
    (hn : IsNiceBorderedDiagram univ H.alpha (upperCircles H) γ) :
    HasSmallFaces p₀ edge P := by
  obtain ⟨_, _, _, hX⟩ := hc
  obtain ⟨m', p', edge', low', up', P', _, _, _, hY, -, hY'⟩ := hn
  obtain ⟨ι, r, hι⟩ := Stabilised.exists_isCodeEmbedding_of_same hγ hY hX
  exact hι.hasSmallFaces (fun d => (hY.2.2.2.2.2.1 d).1) (fun d => (hX.2.2.2.2.2.1 d).1) hY'

namespace NiceCode

/-- A quarter other than the first lies between consecutive ends. -/
theorem exists_ends_of_ne_zero {j : ZMod 4} (h : j ≠ 0) :
    ∃ q q' : Fin (4 * 1), q'.val = q.val + 1 ∧ endOf j = q' ∧ endOf (j + 1) = q :=
  ⟨endOf (j + 1), endOf j, by revert j; decide, rfl, rfl⟩

/-- The points of a corner at the puncture other than the first are between its ends. -/
theorem exists_endPoint_of_mem_punctureCorner {q q' : Fin (4 * 1)} (hq : q'.val = q.val + 1)
    {j : ZMod 4} (hj0 : j ≠ 0) (hj : endOf j = q') (hj' : endOf (j + 1) = q) {x : H.Surface}
    (hx : x ∈ (punctureChart H).symm '' sector j) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, x = endPoint H q q' s t := by
  have hlt : H.angle q' < H.angle q := H.angle_spec.1 (show q < q' by omega)
  have hv : j.val + 1 ≤ 4 := ZMod.val_lt j
  have ha := angleMap_quarter H (i := j.val) (by omega)
  have hb := angleMap_quarter H (i := j.val + 1) hv
  have ha' : endAngle H j.val = H.angle q' + 2 * π := by
    subst hj
    rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl
    exacts [absurd rfl hj0, rfl, rfl, rfl]
  have hb' : endAngle H (j.val + 1) = H.angle q + 2 * π := by
    subst hj'
    rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl
    exacts [absurd rfl hj0, rfl, rfl, rfl]
  push_cast at hb
  rw [← ZMod.natCast_zmod_val j] at hx
  obtain ⟨r, hr, φ, hφ, rfl⟩ := (mem_punctureCorner_iff H (j.val : ℤ)).1 (by simpa using hx)
  push_cast at hφ
  rw [ha, hb, ha', hb'] at hφ
  have hd : 0 < H.angle q - H.angle q' := sub_pos.2 hlt
  refine ⟨(H.angle q + 2 * π - φ) / (H.angle q - H.angle q'), ⟨?_, ?_⟩, r, hr, ?_⟩
  · exact div_pos (by linarith [hφ.2]) hd
  · rw [div_lt_one hd]
    linarith [hφ.1]
  · set s := (H.angle q + 2 * π - φ) / (H.angle q - H.angle q') with hs
    have he : φ = (1 - s) * H.angle q + s * H.angle q' + ((1 : ℤ) : ℝ) * (2 * π) := by
      push_cast
      rw [show (1 - s) * H.angle q + s * H.angle q' = H.angle q - s * (H.angle q - H.angle q')
        by ring, hs, div_mul_cancel₀ _ hd.ne']
      ring
    rw [he, polar_add_int]
    rfl

/-- The coordinates between two consecutive ends are injective. -/
theorem injOn_endPoint {q q' : Fin (4 * 1)} (hq : q'.val = q.val + 1) :
    InjOn (fun p : ℝ × ℝ => endPoint H q q' p.1 p.2) (Ioo 0 1 ×ˢ Ioo 0 1) := by
  intro a ha b hb h
  have hlt : H.angle q' < H.angle q := H.angle_spec.1 (show q < q' by omega)
  have h' := congrArg H.endChart h
  simp only at h'
  rw [(endPoint_spec H q q' a.1 ⟨ha.2.1.le, ha.2.2⟩).2,
    (endPoint_spec H q q' b.1 ⟨hb.2.1.le, hb.2.2⟩).2] at h'
  have hI : ∀ s ∈ Ioo (0 : ℝ) 1, (1 - s) * H.angle q + s * H.angle q' ∈ Ioo (-(2 * π)) 0 :=
    fun s hs => by
    constructor <;> nlinarith [(H.angle_spec.2 q).1, (H.angle_spec.2 q).2,
      (H.angle_spec.2 q').1, (H.angle_spec.2 q').2, hs.1, hs.2]
  obtain ⟨h1, h2⟩ := eq_of_polar_eq ha.2.1 hb.2.1 (hI _ ha.1) (hI _ hb.1) h'
  refine Prod.ext ?_ h1
  have : (a.1 - b.1) * (H.angle q - H.angle q') = 0 := by linarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sub_pos.2 hlt).ne')

/-- A disc in the complement of the curves with one sector of the chart at the puncture is a
rectangle there. -/
theorem isEndRectangle_of_disc {q q' : Fin (4 * 1)} (hq : q'.val = q.val + 1) {j : ZMod 4}
    (hj0 : j ≠ 0) (hj : endOf j = q') (hj' : endOf (j + 1) = q) {E : Set H.Surface}
    (hdisc : Nonempty (↥E ≃ₜ ball (0 : ℂ) 1)) (hE : E ⊆ (H.alphaSet ∪ H.betaSet)ᶜ)
    (hin : (punctureChart H).symm '' sector j ⊆ E)
    (honly : ∀ k x, x ∈ (punctureChart H).symm '' sector k → x ∈ E → k = j) :
    IsEndRectangle H q q' E := by
  set f : ℝ × ℝ → H.Surface := fun p => endPoint H q q' p.1 p.2
  have hcont : ContinuousOn f (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
    refine H.endChart.continuousOn_symm.comp (Continuous.continuousOn ?_) fun p hp => ?_
    · fun_prop
    · rw [H.endChart_spec.2.2.1, mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I,
        mul_one, Complex.norm_real, Real.norm_of_nonneg hp.2.1.le]
      exact hp.2.2
  have hinj := injOn_endPoint (H := H) hq
  have hmaps : MapsTo f (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) E := fun p hp =>
    hin (endPoint_mem_punctureCorner H hq hj0 hj hj' hp.1 hp.2)
  have hnorm : ∀ {p : ℝ × ℝ}, p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 → ‖H.endChart (f p)‖ = p.2 :=
    fun {p} hp => by
    rw [(endPoint_spec H q q' p.1 ⟨hp.2.1.le, hp.2.2⟩).2, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hp.2.1.le]
  -- the points of the disc in the closed disc of radius `3 / 4` are below the height `3 / 4`
  have hlow : E ∩ H.endChart.symm '' closedBall 0 (3 / 4) ⊆
      f '' Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4) := by
    rintro _ ⟨hx, z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at hz
    have hzt : z ∈ H.endChart.target := by
      rw [H.endChart_spec.2.2.1, mem_ball_zero_iff]
      linarith
    obtain ⟨k, hk⟩ := exists_mem_punctureCorner H (H.endChart.map_target hzt)
      fun h => hE hx (Or.inl h)
    obtain rfl := honly k _ hk hx
    obtain ⟨s, hs, t, ht, he⟩ := exists_endPoint_of_mem_punctureCorner hq hj0 hj hj' hk
    have hn := hnorm (p := (s, t)) ⟨hs, ht⟩
    simp only [f, ← he, H.endChart.right_inv hzt] at hn
    exact ⟨(s, t), ⟨hs, ht.1, hn ▸ hz⟩, he.symm⟩
  obtain ⟨φ⟩ := hdisc
  have hclosed : IsClosed (H.endChart.symm '' closedBall 0 (3 / 4)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (H.endChart.continuousOn_symm.mono
      (H.endChart_spec.2.2.1 ▸ closedBall_subset_ball (by norm_num)))).isClosed
  have hcl : closure (f '' Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4)) ∩ E ⊆
      f '' Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4) := by
    rintro x ⟨hx, hxE⟩
    refine hlow ⟨hxE, closure_minimal ?_ hclosed hx⟩
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨_, mem_closedBall_zero_iff.2 ?_, rfl⟩
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hp.2.1.le]
    exact hp.2.2
  obtain ⟨h, hc, hi, himg, heq⟩ := exists_endCoordinates φ hcont hinj hmaps hcl
  refine ⟨h, hc, hi, himg, fun s hs t ht => ⟨fun h' => heq ⟨hs, ht.1, h'⟩, fun h' hmem => ?_⟩⟩
  obtain ⟨p, hp, hpe⟩ := hlow ⟨himg.le ⟨(s, t), ⟨hs, ht⟩, rfl⟩, hmem⟩
  rw [← heq hp] at hpe
  have := hi (show p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 from ⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩)
    ⟨hs, ht⟩ hpe
  rw [this] at hp
  exact h'.not_ge hp.2.2

end NiceCode

open NiceCode

/-- **An analytic diagram that is nice as a bordered diagram is nice.** -/
theorem isNiceBordered_of_isNiceBorderedDiagram (hγ : IsLoopPair H γ)
    (hn : IsNiceBorderedDiagram univ H.alpha (upperCircles H) γ) : IsNiceBordered H := by
  classical
  obtain ⟨d, P, hP⟩ : ∃ d, ∃ P : CurvePair H.Surface d, IsAuxPair H P := ⟨_, exists_auxPair H⟩
  have := finite_alphaBeta hP
  let e := (Finite.equivFin (Option ↥(H.alphaSet ∩ H.betaSet))).symm
  let σ := e.prodCongr (Equiv.refl (ZMod 4))
  have hedge : ∀ d, σ ((σ.symm ∘ codeEdge hP ∘ σ) d) = codeEdge hP (σ d) := fun d =>
    σ.apply_symm_apply _
  set w₀ := H.endChart.symm (1 / 2 : ℝ)
  set P₀ := Finset.univ.filter fun d : Fin (Nat.card (Option ↥(H.alphaSet ∩ H.betaSet))) × ZMod 4 =>
    codeCorner hP (e d.1, d.2) ⊆ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ w₀ with hP₀
  have hcode := isBorderedCodeAt_codeChart hP hγ e hedge (P₀ := P₀) fun d => by simp [hP₀, w₀]
  have hsmall := hasSmallFaces_of_isNiceBorderedDiagram hγ ⟨_, _, _, hcode⟩ hn
  obtain ⟨m', p', edge', low', up', P', pt, c, w, hY, hreg, -⟩ := hn
  refine ⟨fun p hp => ⟨_, isCrossingChart_codeChart hP ⟨p, hp⟩⟩, fun x hx hdis => ?_⟩
  set R := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x
  have hcurves := Stabilised.curves_eq_of_isLoopPair hγ
  have hregion : ∀ y, region univ (H.alphaSet ∪ H.betaSet) y =
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y := fun y => by
    rw [region, ← compl_eq_univ_sdiff]
  have hray : w₀ ∈ H.baseRay := ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hw : w ∉ R := fun hwR => Set.disjoint_left.1 hdis (show w₀ ∈ R by
    rw [show R = connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ w from connectedComponentIn_eq hwR,
      ← hregion, ← Stabilised.baseRegion_eq_region hγ hY]
    exact mem_iUnion₂.2 ⟨w₀, hray,
      mem_connectedComponentIn
        (punctureCorner_subset H 0 (baseRay_subset_punctureCorner H hray)).2⟩)
    hray
  obtain ⟨hdisc, d₀, hd₀⟩ := hreg x (by rw [hcurves]; exact ⟨mem_univ _, hx⟩) (by
    rw [hcurves, hregion]; exact hw)
  rw [hcurves, hregion] at hdisc hd₀
  -- the region contains a corner of the chosen code
  have hmeet : ∀ o, ∀ z ∈ R ∩ codeCorner hP o, codeCorner hP o ⊆ R := fun o z hz => by
    rw [show R = connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ z from
      connectedComponentIn_eq hz.1]
    exact (isPreconnected_codeCorner hP o).subset_connectedComponentIn hz.2
      (codeCorner_subset hP o)
  obtain ⟨d₁, hd₁⟩ : ∃ d₁ : Fin _ × ZMod 4, codeCorner hP (e d₁.1, d₁.2) ⊆ R := by
    obtain ⟨o, ho⟩ : pt d₀.1 ∈ range (codePoint H) := by
      rw [mem_range_codePoint, ← hγ.union_eq H, ← iUnion_range_upperCircles H,
        ← (hγ 0).2.2.1]
      exact (hY.1.2.2.2 _).1 ⟨_, rfl⟩
    set χ := codeChart hP o
    have h0 : (0 : ℂ) ∈ χ.target := (codeChart_target hP o).symm ▸ mem_ball_self one_pos
    have hsrc : pt d₀.1 ∈ χ.source := by
      rw [← ho, ← codeChart_symm_zero hP o]
      exact χ.map_target h0
    have hcl : pt d₀.1 ∈ closure R := closure_mono hd₀ <| by
      have h0' : (0 : ℂ) ∈ (c d₀.1).target := (hY.2.2.1 _).1.symm ▸ mem_ball_self one_pos
      rw [← (hY.2.2.1 d₀.1).2.1]
      refine ((continuous_subtype_val.continuousAt.comp ((c d₀.1).continuousAt_symm h0')
        ).continuousWithinAt).mem_closure_image (s := sector d₀.2) ?_
      obtain ⟨z, hz⟩ := Manifold3.sector_nonempty d₀.2
      refine mem_closure_of_tendsto (f := fun t : ℝ => (t : ℂ) * z) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
      · have : Continuous fun t : ℝ => (t : ℂ) * z := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
        exact Manifold3.smul_mem_sector hz ht.1 ht.2.le
    obtain ⟨z, hzs, hzR⟩ := mem_closure_iff.1 hcl _ χ.open_source hsrc
    obtain ⟨k, hk⟩ : ∃ k, z ∈ codeCorner hP (o, k) := by
      have hzc : z ∉ H.alphaSet ∪ H.betaSet := connectedComponentIn_subset _ _ hzR
      rcases o with _ | o
      · exact exists_mem_punctureCorner H hzs fun h => hzc (Or.inl h)
      · have hb : χ z ∈ ball (0 : ℂ) 1 := codeChart_target hP (some o) ▸ χ.map_source hzs
        have hax := codeChart_some_axes hP o hb
        rw [χ.left_inv hzs] at hax
        obtain ⟨k, hk⟩ := Manifold3.exists_mem_sector (mem_ball_zero_iff.1 hb)
          (fun h => hzc (Or.inr (hax.2.2 h))) (fun h => hzc (Or.inl (hax.1.2 h)))
        exact ⟨k, _, hk, χ.left_inv hzs⟩
    exact ⟨(e.symm o, k), by rw [e.apply_symm_apply]; exact hmeet _ z ⟨hzR, hk⟩⟩
  have hd₁P : d₁ ∉ P₀ := fun h => by
    rw [hP₀, Finset.mem_filter] at h
    obtain ⟨z, hz⟩ := nonempty_codeCorner hP (e d₁.1, d₁.2)
    refine Set.disjoint_left.1 hdis ?_ hray
    rw [show R = connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ z from
      connectedComponentIn_eq (hd₁ hz), ← connectedComponentIn_eq (h.2 hz)]
    exact mem_connectedComponentIn
      (punctureCorner_subset H 0 (baseRay_subset_punctureCorner H hray)).2
  have hface := mem_faceOf_iff hP e hedge hdisc hd₁
  set F := faceOf (σ.symm ∘ codeEdge hP ∘ σ) d₁
  -- the corners at the crossings other than the puncture
  have hcount : ∀ n : ℕ, (F.filter fun a => ¬ a.1 = e.symm none).card = n →
      HasCorners H.alphaSet H.betaSet n R := by
    rintro n rfl c' hc'
    refine (Manifold3.encard_corner_eq ⟨x, by rw [← compl_eq_univ_sdiff]⟩ hc'
      (isCrossingChart_codeChart hP)).trans ?_
    rw [← encard_coe_eq_coe_finsetCard, ← (show Function.Injective
      fun a : ↥(H.alphaSet ∩ H.betaSet) × ZMod 4 => (e.symm (some a.1), a.2) from fun a b hab => by
        simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Option.some.injEq] at hab
        exact Prod.ext hab.1 hab.2).injOn.encard_image]
    congr 1
    ext ⟨p, k⟩
    simp only [Finset.coe_filter, mem_ofPred_eq, hface, mem_image, Prod.mk.injEq, cornerSet_onUniv]
    constructor
    · rintro ⟨a, ha, rfl, rfl⟩
      exact ⟨by rw [e.apply_symm_apply]; exact ha, by simp⟩
    · rintro ⟨h, hp⟩
      obtain ⟨z, hz⟩ : ∃ z, e p = some z := Option.ne_none_iff_exists'.1
        fun h => hp (by rw [← h, e.symm_apply_apply])
      exact ⟨(z, k), hz ▸ h, by rw [← hz, e.symm_apply_apply], rfl⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := F) fun a => a.1 = e.symm none
  have h := hsmall d₁ hd₁P
  by_cases hat : e.symm none ∈ F.image Prod.fst
  · rw [if_pos hat] at h
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h.2
    obtain ⟨haF, hap⟩ := Finset.mem_filter.1 (ha.symm ▸ Finset.mem_singleton_self a)
    have hin : (punctureChart H).symm '' sector a.2 ⊆ R := by
      have := (hface a).1 haF
      rwa [hap, e.apply_symm_apply] at this
    have honly : ∀ k z, z ∈ (punctureChart H).symm '' sector k → z ∈ R → k = a.2 := by
      intro k z hz hzR
      have hm : (e.symm none, k) ∈ F.filter fun a => a.1 = e.symm none :=
        Finset.mem_filter.2 ⟨(hface _).2 (by
          rw [e.apply_symm_apply]; exact hmeet _ z ⟨hzR, hz⟩), rfl⟩
      rw [ha, Finset.mem_singleton] at hm
      exact congrArg Prod.snd hm
    have hne : a.2 ≠ 0 := fun h0 => Set.disjoint_left.1 hdis
      (hin (h0.symm ▸ baseRay_subset_punctureCorner H hray)) hray
    obtain ⟨q, q', hq, hj, hj'⟩ := exists_ends_of_ne_zero hne
    refine Or.inr ⟨q, q', hq, isEndRectangle_of_disc hq hne hj hj' hdisc
      (connectedComponentIn_subset _ _) hin honly, hcount 2 ?_⟩
    rw [h.2, h.1] at hsum
    omega
  · rw [if_neg hat] at h
    have hnone : (F.filter fun a => a.1 = e.symm none) = ∅ :=
      Finset.filter_false_of_mem fun a ha hap => hat (Finset.mem_image.2 ⟨a, ha, hap⟩)
    rw [hnone, Finset.card_empty, zero_add] at hsum
    refine Or.inl ⟨Set.disjoint_left.2 fun z hzR hz => ?_, hdisc, h.imp
      (fun h2 => hcount 2 (hsum.trans h2)) fun h4 => hcount 4 (hsum.trans h4)⟩
    obtain ⟨k, hk⟩ := exists_mem_punctureCorner H hz
      fun h => (connectedComponentIn_subset _ _ hzR) (Or.inl h)
    exact hat (Finset.mem_image.2 ⟨(e.symm none, k), (hface _).2 (by
      rw [e.apply_symm_apply]; exact hmeet _ z ⟨hzR, hk⟩), rfl⟩)

/-- An analytic diagram of the torus is nice exactly when its curves and loops are, as a bordered
diagram. -/
theorem isNiceBorderedDiagram_iff_isNiceBordered (hγ : IsLoopPair H γ) :
    IsNiceBorderedDiagram univ H.alpha (upperCircles H) γ ↔ IsNiceBordered H :=
  ⟨isNiceBordered_of_isNiceBorderedDiagram hγ, fun h =>
    let ⟨_, _, _, _, _, _, _, _, hn⟩ := exists_isBorderedCode_of_isNiceBordered H h hγ
    hn⟩

end FloerTheory.BorderedUniqueness

end
