/-
The slid circle of a site as a graph over the circle that was slid.
-/
import Canon.Bridge.Proofs.Sutured.Nice.BandSum.Regions
import Canon.Lemmas.FurtherProofs.BorderedSlides.ArcWindow
import Canon.Lemmas.FurtherProofs.BorderedSlides.CircleLine
import Canon.Lemmas.FurtherProofs.BorderedSlides.LongCurveIsotopy

/-!
# Slid circles in the plane

Coordinates of the plane make the circle that is slid the real axis, with the circle it is slid
over round a hole below the axis.  When the bridge runs in the gate between them, the slid circle
is isotopic, off the hole, to the graph that passes below the hole.

## Main results

* `FurtherProofs.BorderedSlides.exists_isOpen_parallel`: the parallel of the second circle stays
  on its side.
* `FurtherProofs.BorderedSlides.exists_supportedFamily_slid`: the isotopy.
-/

open Set Function Filter Topology
open Canon.Floer.Heegaard
open Canon.Floer.Heegaard.Slide (loopX loopY loopX_mem_Icc loopY_mem_Icc
  exists_abs_loopX_sub_lt)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.BorderedSlides

/-- **The parallel of the second circle.**  Two disjoint compact sets have a neighbourhood such that
the parallel to the second one at a site whose ends stay there does not change sides. -/
theorem exists_isOpen_parallel {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {a c V V₁ V₂ : Set Y}
    (ha : IsCompact a) (hc : IsCompact c) (hac : Disjoint a c) (hV : IsOpen V) (hcV : c ⊆ V)
    (h₁ : IsOpen V₁) (h₂ : IsOpen V₂) (h₁₂ : Disjoint V₁ V₂) (hV' : V \ c ⊆ V₁ ∪ V₂) :
    ∃ O, IsOpen O ∧ a ⊆ O ∧ c ⊆ O ∧ ∀ {m n : ℕ} {X : CurveSystem Y m n}
      {o : Canon.ManifoldOrientation (𝓡 2) Y} (site : X.SlideSite o), X.beta site.over = c →
      (∀ q ∈ bridgeDomain site.width, 2 ≤ q.2 → site.map q ∈ O) → site.map (0, 5 / 2) ∉ V₁ →
      ∀ x, site.map (x, 5 / 2) ∈ V₂ := by
  obtain ⟨A, C, hA, hC, haA, hcC, hAC⟩ := SeparatedNhds.of_isCompact_isCompact ha hc hac
  refine ⟨A ∪ C ∩ V, hA.union (hC.inter hV), haA.trans subset_union_left,
    (subset_inter hcC hcV).trans subset_union_right, fun {m n X o} site hover hO h0 x => ?_⟩
  have hsub : {q : ℝ × ℝ | 2 < q.2} ⊆ bridgeDomain site.width := fun q hq => .inr (.inl hq)
  have hcont := site.continuousOn_map
  have hVC : site.map '' {q | 2 < q.2} ⊆ C ∩ V := by
    refine IsPreconnected.subset_right_of_subset_union hA (hC.inter hV)
      (hAC.mono_right inter_subset_left) ?_ ⟨site.map (0, 3), ⟨_, by norm_num, rfl⟩, ?_⟩
      (((convex_Ioi (2 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ)).isPreconnected.image _
        (hcont.mono hsub))
    · rintro _ ⟨q, hq, rfl⟩
      exact hO q (hsub hq) (le_of_lt hq)
    · have h : site.map (0, 3) ∈ c := hover ▸ site.map_mem_beta_over
      exact ⟨hcC h, hcV h⟩
  have hsub' : {q : ℝ × ℝ | q.2 ∈ Ioo 2 3} ⊆ {q | 2 < q.2} := fun q hq => hq.1
  have hV₁₂ : site.map '' {q | q.2 ∈ Ioo 2 3} ⊆ V₁ ∪ V₂ := by
    rintro _ ⟨q, hq, rfl⟩
    refine hV' ⟨(hVC (mem_image_of_mem _ (hsub' hq))).2, fun h => ?_⟩
    have h' : site.map q ∈ X.betaUnion := mem_iUnion.2 ⟨site.over, hover ▸ h⟩
    rcases (site.beta_iff q (hsub (hsub' hq))).1 h' with h | h
    · linarith [hq.1]
    · linarith [hq.2]
  have hmem : ∀ x : ℝ, site.map (x, 5 / 2) ∈ site.map '' {q | q.2 ∈ Ioo 2 3} := fun x =>
    ⟨_, by norm_num, rfl⟩
  exact IsPreconnected.subset_right_of_subset_union h₁ h₂ h₁₂ hV₁₂
    ⟨_, hmem 0, (hV₁₂ (hmem 0)).resolve_left h0⟩
    (((convex_Ioo (2 : ℝ) 3).linear_preimage (LinearMap.snd ℝ ℝ ℝ)).isPreconnected.image _
      (hcont.mono (hsub'.trans hsub))) (hmem x)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {m n : ℕ}
  {X : CurveSystem Y m n} {o : Canon.ManifoldOrientation (𝓡 2) Y}

/-- **The slid circle in the plane.**  Let one circle be the real axis in coordinates of the plane
and the other one the rim of the hole of a window, and let the bridge of a site run in its gate, the
parallel of the second circle too.  Then an isotopy off the hole with compact support carries the
graph of the window to the slid circle. -/
theorem exists_supportedFamily_slid (site : X.SlideSite o) (hd : Pairwise (Disjoint on X.beta))
    {f a : Circle → Y} (hf : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ f)
    (hfr : range f = site.slidCircle) (ha : Continuous a) (hai : Injective a)
    (har : range a = X.beta site.src) {e : OpenPartialHomeomorph ℂ Y}
    (he : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target) {φ : ℝ → ℝ} {K A B : Set ℂ}
    (h : IsSlideWindow φ K A B) (hAe : A ⊆ e.source)
    (hsrc : ∀ v ∈ A, e v ∈ X.beta site.src ↔ v.im = 0)
    (hAK : ∀ v ∈ A ∩ K, e v ∈ X.beta site.over) (hover : X.beta site.over ⊆ e '' (A ∩ K))
    (hstrip : ∀ x y, |x| < site.width → 0 < y → y < 3 → site.map (x, y) ∈ e '' B)
    (hring : ∀ x, site.map (x, 5 / 2) ∈ e '' B) :
    ∃ Θ : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily Kᶜ Θ ∧
      (∀ v ∉ K, e (Θ 1 v) ∈ site.slidCircle ↔ v.im = φ v.re) ∧
      site.slidCircle \ e '' Kᶜ = X.beta site.src \ e '' Kᶜ := by
  obtain ⟨hφ, hφ0, ⟨R, hφR⟩, hK, hKc, hA, hKA, hKφ, hBK, hB, hBA, hBφ, hB0⟩ := h
  have hw := site.width_pos
  have hw' := site.width_le
  have hBsub : B ⊆ A := subset_closure.trans hBA
  have hBc : IsCompact (closure B) := hB.isCompact_closure
  have hcont : ContinuousOn e A := he.continuousOn.mono hAe
  have hinj : ∀ {v v'}, v ∈ A → v' ∈ A → e v = e v' → v = v' := fun hv hv' h =>
    e.injOn (hAe hv) (hAe hv') h
  have hmod : ∀ x y (l : ℤ), site.map (x - l, y) = site.map (x, y) := fun x y l => by
    rw [← site.map_add_int (x - l) y l, sub_add_cancel]
  -- the foot of the bridge is at the edge of the gate
  have hfoot : ∀ x, |x| < site.width → site.map (x, 0) ∈ e '' closure B := fun x hx => by
    have h1 : Tendsto (fun y : ℝ => site.map (x, y)) (𝓝[>] 0) (𝓝 (site.map (x, 0))) := by
      have h2 : ContinuousAt site.map (x, 0) := (site.contMDiffAt _ (.inl one_pos)).continuousAt
      exact (h2.tendsto.comp
        (Continuous.tendsto (f := fun y : ℝ => (x, y)) (by fun_prop) 0)).mono_left
          nhdsWithin_le_nhds
    refine (hBc.image_of_continuousOn (hcont.mono hBA)).isClosed.mem_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 3 by norm_num)] with y hy
    exact image_mono subset_closure (hstrip x y hx hy.1 hy.2)
  -- the two circles differ in the gate
  have h1 : site.slidCircle ⊆ X.beta site.src ∪ e '' B := by
    rintro _ ⟨u, rfl⟩
    show site.map (loopX site.width (2 * π * u), loopY site.width (2 * π * u)) ∈ _
    set x := loopX site.width (2 * π * u) with hx
    have hy := loopY_mem_Icc site.width (2 * π * u)
    have hxy := exists_abs_loopX_sub_lt hw hw' (s := 2 * π * u)
    set y := loopY site.width (2 * π * u)
    rcases eq_or_ne y 0 with h0 | h0
    · exact .inl (h0 ▸ site.map_mem_beta_src)
    rcases eq_or_ne y (5 / 2) with h5 | h5
    · exact .inr (h5 ▸ hring x)
    · obtain ⟨l, hl⟩ := hxy h0 h5
      rw [← hmod x y l]
      exact .inr (hstrip _ _ (by linarith) (hy.1.lt_of_ne h0.symm) (by linarith [hy.2]))
  have h2 : X.beta site.src ⊆ site.slidCircle ∪ e '' closure B := by
    rw [← site.range_src]
    rintro _ ⟨x, rfl⟩
    by_cases h : ∀ l : ℤ, site.width / 2 ≤ |x - l|
    · exact .inl ((site.mem_slidCircle_iff_of_forall (.inl one_pos) h).2 (.inl rfl))
    · push Not at h
      obtain ⟨l, hl⟩ := h
      refine .inr ?_
      show site.map (x, 0) ∈ _
      rw [← hmod x 0 l]
      exact hfoot _ (by linarith)
  have hslid : ∀ v ∈ A, e v ∈ site.slidCircle → v.im = 0 ∨ v ∈ B := fun v hv h => by
    rcases h1 h with h | ⟨v', hv', h'⟩
    · exact .inl ((hsrc v hv).1 h)
    · exact .inr (hinj (hBsub hv') hv h' ▸ hv')
  have hdis := site.disjoint_slidCircle_beta hd site.src_ne_over.symm
  have hKS : A ∩ e ⁻¹' range f ⊆ Kᶜ := fun v hv hvK =>
    Set.disjoint_left.1 hdis (hfr ▸ hv.2) (hAK v ⟨hv.1, hvK⟩)
  obtain ⟨R₁, hR₁⟩ := (hBc.union hK).isBounded.subset_closedBall 0
  have hfar : ∀ v : ℂ, R₁ < ‖v‖ → v ∉ closure B ∧ v ∉ K := fun v hv => by
    have h : v ∉ closure B ∪ K := fun h => by linarith [mem_closedBall_zero_iff.1 (hR₁ h)]
    exact ⟨fun h' => h (.inl h'), fun h' => h (.inr h')⟩
  have hlong : IsLongCurve (A ∩ e ⁻¹' range f) := by
    refine isLongCurve_preimage hf ha hai he he' hA hAe hK.isClosed.isOpen_compl hKA hKS
      (fun v hv => hKA fun hvK => (hKφ v hvK).2.ne hv) (fun v hv => har ▸ hsrc v hv) ?_ (R := R₁)
      fun v hv => ⟨hKA (hfar v hv).2, ?_⟩
    · rw [hfr, har]
      refine Subset.antisymm (fun y hy => ⟨(h1 hy.1).resolve_right fun h =>
        hy.2 (image_mono hBsub h), hy.2⟩) fun y hy => ⟨(h2 hy.1).resolve_right fun h =>
        hy.2 (image_mono hBA h), hy.2⟩
    · have hvA := hKA (hfar v hv).2
      rw [hfr, ← hsrc v hvA]
      refine ⟨fun h => (h1 h).resolve_right ?_, fun h => (h2 h).resolve_right ?_⟩
      · rintro ⟨v', hv', h'⟩
        exact (hfar v hv).1 (subset_closure (hinj (hBsub hv') hvA h' ▸ hv'))
      · rintro ⟨v', hv', h'⟩
        exact (hfar v hv).1 (hinj (hBA hv') hvA h' ▸ hv')
  -- the middle line of the bridge
  have hdom : ∀ y, ((0 : ℝ), y) ∈ bridgeDomain site.width := fun y =>
    .inr (.inr ⟨0, by simpa using hw⟩)
  have hmiss : ∀ y, site.map (0, y) ∉ site.slidCircle := fun y h => by
    obtain ⟨l, s, hs⟩ := (site.mem_slidCircle_iff (hdom y)).1 h
    have h3 := loopX_mem_Icc hw' s
    rw [show loopX site.width s = 0 - l from congrArg Prod.fst hs] at h3
    have h4 : (l : ℝ) < 0 := by linarith [h3.1]
    have h5 : (-1 : ℝ) < l := by linarith [h3.2]
    have h4' : l < 0 := by exact_mod_cast h4
    have h5' : -1 < l := by exact_mod_cast h5
    omega
  obtain ⟨p₀, hp₀, hep⟩ := hfoot 0 (by simpa using hw)
  have hp₀i : p₀.im = 0 := (hsrc p₀ (hBA hp₀)).1 (hep ▸ site.map_mem_beta_src)
  have hp₀φ : φ p₀.re < 0 := (hφ0 _).lt_of_ne (hB0 p₀ hp₀ hp₀i)
  have hmid : ∀ y ∈ Icc (0 : ℝ) 3, ∃ v ∈ A, e v = site.map (0, y) ∧ φ v.re < v.im := by
    intro y hy
    rcases hy.1.eq_or_lt with rfl | h0
    · exact ⟨p₀, hBA hp₀, hep, hp₀i ▸ hp₀φ⟩
    rcases hy.2.eq_or_lt with rfl | h3
    · obtain ⟨v, hv, h⟩ := hover site.map_mem_beta_over
      exact ⟨v, hv.1, h, (hKφ v hv.2).1⟩
    · obtain ⟨v, hv, h⟩ := hstrip 0 y (by simpa using hw) h0 h3
      exact ⟨v, hBsub hv, h, (hBφ v hv).1⟩
  set M : Set ℂ := (fun y => e.symm (site.map (0, y))) '' Icc 0 3 with hMdef
  have hMc : ContinuousOn (fun y => e.symm (site.map (0, y))) (Icc 0 3) := by
    refine he'.continuousOn.comp (site.continuousOn_map.comp (by fun_prop) fun y _ => hdom y)
      fun y hy => ?_
    obtain ⟨v, hv, h, -⟩ := hmid y hy
    exact h ▸ e.map_source (hAe hv)
  have hM : ∀ v ∈ M, v ∈ A ∧ φ v.re < v.im ∧ e v ∉ site.slidCircle := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨v, hv, h, h'⟩ := hmid y hy
    have hv' : e.symm (site.map (0, y)) = v := by rw [← h, e.left_inv (hAe hv)]
    simp only [hv']
    exact ⟨hv, h', h ▸ hmiss y⟩
  have hp₀M : p₀ ∈ M := ⟨0, by simp, by
    show e.symm (site.map (0, 0)) = p₀
    rw [← hep, e.left_inv (hAe (hBA hp₀))]⟩
  obtain ⟨p₃, hp₃, h3⟩ := hover site.map_mem_beta_over
  have hp₃M : p₃ ∈ M := ⟨3, by simp, by
    show e.symm (site.map (0, 3)) = p₃
    rw [← h3, e.left_inv (hAe hp₃.1)]⟩
  -- the isotopy
  set T : Set ℂ := (fun t : ℝ => p₀ + t • Complex.I) '' Icc 0 1 with hTdef
  have hT : ∀ v ∈ T, v ∈ M ∨ v.re = p₀.re ∧ 0 < v.im := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | h0
    · exact .inl (by simpa using hp₀M)
    · exact .inr ⟨by simp, by simpa [hp₀i] using h0⟩
  have hTc : Continuous fun t : ℝ => p₀ + t • Complex.I := by fun_prop
  set E : Set ℂ := {v | 1 ≤ v.im} ∪ T ∪ (M ∪ K) with hE
  have hEc : IsClosed E := ((isClosed_le continuous_const Complex.continuous_im).union
    (isCompact_Icc.image hTc).isClosed).union
      ((isCompact_Icc.image_of_continuousOn hMc).isClosed.union hK.isClosed)
  have hEp : IsPreconnected E := by
    refine IsPreconnected.union p₀ (.inr ⟨0, by simp, by simp⟩) (.inl hp₀M)
      (IsPreconnected.union (p₀ + (1 : ℝ) • Complex.I) (by simp [hp₀i]) ⟨1, by simp, rfl⟩
        (convex_halfSpace_im_ge 1).isPreconnected (isPreconnected_Icc.image _ hTc.continuousOn))
      (IsPreconnected.union p₃ hp₃M hp₃.2 (isPreconnected_Icc.image _ hMc) hKc)
  have hE₀ : Disjoint {v : ℂ | v.im = φ v.re} E := by
    refine Set.disjoint_left.2 fun v (hv : v.im = φ v.re) hvE => ?_
    rcases hvE with (h | h) | h | h
    · linarith [hφ0 v.re, show 1 ≤ v.im from h]
    · rcases hT v h with h | h
      · exact (hM v h).2.1.ne' hv
      · linarith [hφ0 v.re]
    · exact (hM v h).2.1.ne' hv
    · exact (hKφ v h).1.ne' hv
  have hE₁ : Disjoint (A ∩ e ⁻¹' range f) E := by
    refine Set.disjoint_left.2 fun v hv hvE => ?_
    have hvS : e v ∈ site.slidCircle := hfr ▸ hv.2
    have him : v.im ≤ 0 := (hslid v hv.1 hvS).elim le_of_eq fun h => (hBφ v h).2.le
    rcases hvE with (h | h) | h | h
    · linarith [show 1 ≤ v.im from h]
    · rcases hT v h with h | h
      · exact (hM v h).2.2 hvS
      · linarith
    · exact (hM v h).2.2 hvS
    · exact hKS hv h
  obtain ⟨Θ, hΘ, himg⟩ := (isLongCurve_graph hφ hφR).exists_supportedFamily hlong hEp hEc hE₀ hE₁
    fun y hy => .inl (.inl (by simpa using hy))
  have hΘK : Manifold.IsSupportedFamily Kᶜ Θ :=
    hΘ.mono (compl_subset_compl.2 fun v hv => .inr (.inr hv))
  refine ⟨Θ, hΘK, fun v hv => ?_, ?_⟩
  · have h4 : Θ 1 v ∈ A := hKA ((hΘK.mem_iff 1 v).2 hv)
    have h5 : Θ 1 v ∈ A ∩ e ⁻¹' range f ↔ v.im = φ v.re := by
      rw [← himg, (hΘ.bijective 1).1.mem_set_image]
      rfl
    rw [← h5, ← hfr]
    exact ⟨fun h => ⟨h4, h⟩, fun h => h.2⟩
  · have hBK' : B ⊆ Kᶜ := fun v hv hvK => Set.disjoint_left.1 hBK hv hvK
    have hcBK : ∀ v ∈ closure B, e v ∈ X.beta site.src → v ∈ Kᶜ := fun v hv h hvK =>
      (hKφ v hvK).2.ne ((hsrc v (hBA hv)).1 h)
    refine Subset.antisymm (fun y hy => ⟨(h1 hy.1).resolve_right fun h =>
      hy.2 (image_mono hBK' h), hy.2⟩) fun y hy => ⟨(h2 hy.1).resolve_right ?_, hy.2⟩
    rintro ⟨v, hv, rfl⟩
    exact hy.2 ⟨v, hcBK v hv hy.1, rfl⟩

end FurtherProofs.BorderedSlides
