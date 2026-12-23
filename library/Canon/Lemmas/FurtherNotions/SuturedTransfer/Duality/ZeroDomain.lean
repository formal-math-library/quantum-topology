/-
A map to the circle with zero dual domain lifts to the line.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.CircleGlue
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.DualDomain
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.IsolatedPoints
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Lemmas.Sutured.Slides.Realise.SaddleBand

/-!
# Maps with zero dual domain

If the domain dual to a map to the circle is zero, the two lifts on the surface fit together to one
on the whole surface.  Followed along the trajectories and joined to the lifts from the bottom and
from the top it gives a lift off the zeros of the gradient-like field, and so everywhere.

## Main results

* `FurtherNotions.SuturedTransfer.exists_lift_of_isDualDomain`: the lift.
* `FurtherNotions.SuturedTransfer.exists_sq_of_isDualDomain`: the map is a square.
-/

open scoped Manifold ContDiff Topology Real unitInterval
open Set Filter Function Topology Sutured Manifold3

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}
  {S : Type*} [TopologicalSpace S] {d : ℕ} {ι : S → M} {C : Fin d → Circle → S} {a : Fin d → M}

/-- An orbit that comes from a zero reaches the middle level. -/
theorem exists_time_zero_of_tendsto (H : Slides.IsSideFlow ι C a v g Θ)
    (hsad : ∀ i, ∃ k Φ, IsSaddleChart v (a i) k Φ) {q : M} (hv : v q ≠ 0) {i : Fin d}
    (hlim : Tendsto (fun t => Θ t q) atBot (𝓝 (a i))) : ∃ t, g (Θ t q) = 0 := by
  obtain ⟨k, Φ, hΦ⟩ := hsad i
  obtain ⟨ρ, η, HB, -⟩ := hΦ.exists_isSaddleBand H.flow (H.height_neg i)
    ((isCompact_range (H.isEmbedding_circle i).continuous).image H.isEmbedding.continuous)
    ((range_nonempty _).image _) (H.image_range i) univ_mem
  obtain ⟨t, ht | ⟨⟨s, hs⟩, -⟩⟩ := (hlim.eventually (hΦ.eventually_hit H.flow HB one_pos)).exists
  · have hc := H.flow.contMDiff_height.continuous
    have h1 : g (a i) ≤ g (Θ t q) := (H.flow.monotone_height q).le_of_tendsto
      ((hc.tendsto _).comp hlim) t
    have h2 : g (Θ 1 (Θ t q)) ≤ g (a i) := (H.flow.monotone_height (Θ t q)).ge_of_tendsto
      ((hc.tendsto _).comp ht) 1
    have h3 := H.flow.strictMono_height (H.flow.field_flow_ne_zero hv t) one_pos
    simp only [H.flow.map_zero] at h3
    linarith
  · exact ⟨s + t, by rwa [H.flow.map_add]⟩

/-- The points whose orbits cross the middle level. -/
def crossingPart (v : ∀ q : M, TangentSpace (𝓡∂ 3) q) (g : M → ℝ) (Θ : ℝ → M → M) : Set M :=
  {q | q ∈ (𝓡∂ 3).interior M ∧ v q ≠ 0 ∧ ∃ t, g (Θ t q) = 0}

/-- A point of the lower side that is not a zero comes from the bottom or crosses the middle
level. -/
theorem exists_time_lt_or_mem_crossingPart (H : Slides.IsSideFlow ι C a v g Θ)
    (hsad : ∀ i, ∃ k Φ, IsSaddleChart v (a i) k Φ) {q : M} (hq : q ∉ range a) (hg : g q ≤ 0) {c : ℝ}
    (hc : -1 < c) : (∃ t, g (Θ t q) < c) ∨ q ∈ crossingPart v g Θ := by
  rcases le_or_gt (g q) (-1) with h1 | h1
  · exact Or.inl ⟨0, by rw [H.flow.map_zero]; linarith⟩
  have hv : v q ≠ 0 := fun h0 => hq (H.mem_range q h0 h1 hg)
  by_cases hno : ∀ i, ¬ Tendsto (fun t => Θ t q) atBot (𝓝 (a i))
  · exact Or.inl (exists_time_lt H hv hg hno hc)
  · push Not at hno
    obtain ⟨i, hi⟩ := hno
    obtain ⟨t, ht⟩ := (hi.eventually
      ((Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).mem_nhds (H.mem_interior i))).exists
    exact Or.inr ⟨(H.flow.mem_interior_iff t q).1 ht, hv, exists_time_zero_of_tendsto H hsad hv hi⟩

omit [CompactSpace M] in
/-- **Lifts along the orbits.**  A lift on the middle level gives one at all points whose orbits
cross it. -/
theorem exists_lift_crossingPart (H : Slides.IsSideFlow ι C a v g Θ) (θ : C(M, Circle)) {f : S → ℝ}
    (hf : Continuous f) (hfθ : ∀ z, Circle.exp (f z) = θ (ι z)) :
    ∃ F : M → ℝ, ContinuousOn F (crossingPart v g Θ) ∧
      (∀ q ∈ crossingPart v g Θ, Circle.exp (F q) = θ q) ∧ ∀ z, F (ι z) = f z := by
  classical
  let A := crossingPart v g Θ
  have hA : ∀ q : A, (q : M) ∈ (𝓡∂ 3).interior M ∧ v q ≠ 0 ∧ ∃ t, g (Θ t q) = 0 := fun q => q.2
  let τ : A → ℝ := fun q => levelTime g Θ 0 q
  have hτ : Continuous τ := continuous_iff_continuousAt.2 fun q =>
    (H.flow.continuousAt_levelTime (hA q).2.1 (hA q).2.2).comp continuousAt_subtype_val
  have hp : ∀ q : A, ∃ z, ι z = Θ (τ q) q := fun q => by
    obtain ⟨z, hz⟩ := H.range_eq.superset ⟨(H.flow.mem_interior_iff (τ q) q).2 (hA q).1,
      IsHeightFlow.apply_levelTime (hA q).2.2⟩
    exact ⟨z, hz⟩
  choose p hp using hp
  have hpc : Continuous p := H.isEmbedding.isInducing.continuous_iff.2
    ((H.flow.continuous_flow.comp (hτ.prodMk continuous_subtype_val)).congr fun q => (hp q).symm)
  let G : C(I × A, Circle) := ⟨fun x => θ (Θ ((1 - (x.1 : ℝ)) * τ x.2) x.2), θ.continuous.comp
    (H.flow.continuous_flow.comp (((continuous_const.sub (continuous_subtype_val.comp
      continuous_fst)).mul (hτ.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp continuous_snd)))⟩
  let f' : C(A, ℝ) := ⟨f ∘ p, hf.comp hpc⟩
  have G0 : ∀ q, G (0, q) = Circle.exp (f' q) := fun q => by
    show θ (Θ ((1 - ((0 : I) : ℝ)) * τ q) q) = Circle.exp (f (p q))
    rw [hfθ, hp]
    simp
  let L := Circle.isCoveringMap_exp.liftHomotopy G f' G0
  have hL : ∀ x, Circle.exp (L x) = G x :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts G f' G0)
  refine ⟨fun q => if h : q ∈ A then L (1, ⟨q, h⟩) else 0, ?_, fun q hq => ?_, fun z => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (L.continuous.comp (Continuous.prodMk_right (1 : I))).congr fun q =>
      (show (if h : (q : M) ∈ A then L (1, ⟨q, h⟩) else 0) = L (1, q) from dif_pos q.2).symm
  · beta_reduce
    rw [dif_pos hq, hL]
    show θ (Θ ((1 - ((1 : I) : ℝ)) * τ ⟨q, hq⟩) q) = θ q
    simp [H.flow.map_zero]
  · obtain ⟨h1, h2⟩ := H.range_eq.subset (mem_range_self z)
    have hv : v (ι z) ≠ 0 := fun h0 => by
      obtain ⟨i, hi⟩ := H.mem_range _ h0 (by linarith) h2.le
      have := H.height_neg i
      rw [hi, h2] at this
      exact lt_irrefl _ this
    have hz : ι z ∈ A := ⟨h1, hv, 0, by rwa [H.flow.map_zero]⟩
    have hτz : τ ⟨ι z, hz⟩ = 0 := H.flow.levelTime_eq hv (by rwa [H.flow.map_zero])
    have hpz : p ⟨ι z, hz⟩ = z := H.isEmbedding.injective (by rw [hp, hτz, H.flow.map_zero])
    beta_reduce
    rw [dif_pos hz]
    have hc := Circle.isCoveringMap_exp.const_of_comp
      (L.continuous.comp (Continuous.prodMk_left (⟨ι z, hz⟩ : A))) (fun s s' => by
        show Circle.exp (L (s, _)) = Circle.exp (L (s', _))
        rw [hL, hL]
        show θ (Θ ((1 - (s : ℝ)) * τ ⟨ι z, hz⟩) (ι z)) = θ (Θ ((1 - (s' : ℝ)) * τ ⟨ι z, hz⟩) (ι z))
        rw [hτz, mul_zero, mul_zero]) 1 0
    refine hc.trans ((Circle.isCoveringMap_exp.liftHomotopy_zero G f' G0 _).trans ?_)
    show f (p _) = f z
    rw [hpz]

omit [CompactSpace M] in
/-- The points whose orbits cross the middle level form an open set. -/
theorem isOpen_crossingPart (h : IsHeightFlow v g Θ) : IsOpen (crossingPart v g Θ) :=
  isOpen_iff_mem_nhds.2 fun q ⟨hqi, hq, hex⟩ => by
    filter_upwards [(Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).mem_nhds hqi,
      h.eventually_field_ne_zero hq, h.eventually_levelTime_mem hq hex one_pos]
      with y hy1 hy2 hy3 using ⟨hy1, hy2, hy3.1⟩

omit [CompactSpace M] in
/-- Below a low level there are no zeros: the points that come from there form an open set kept by
the flow, and those on the middle level are off the circles. -/
theorem exists_low_level (H : Slides.IsSideFlow ι C a v g Θ) {b₀ : ℝ} (hb₀ : -1 < b₀) :
    ∃ b, -1 < b ∧ b < b₀ ∧ b < 0 ∧ IsOpen {q | ∃ t, g (Θ t q) < b} ∧
      (∀ q s, (∃ t, g (Θ t q) < b) → ∃ t, g (Θ t (Θ s q)) < b) ∧
      ∀ z, (∃ t, g (Θ t (ι z)) < b) → z ∉ circleSet C := by
  have hgc := H.flow.contMDiff_height.continuous
  obtain ⟨b, ⟨hbb, hb0, hba⟩, hb⟩ : ∃ b, (b < b₀ ∧ b < 0 ∧ ∀ i, b < g (a i)) ∧ -1 < b := by
    have h1 : ∀ i, -1 < g (a i) := fun i => (abs_lt.1 (H.flow.abs_lt_one _ (H.mem_interior i))).1
    have hev : ∀ᶠ b in 𝓝[>] (-1 : ℝ), b < b₀ ∧ b < 0 ∧ ∀ i, b < g (a i) :=
      nhdsWithin_le_nhds ((eventually_lt_nhds hb₀).and ((eventually_lt_nhds (by norm_num)).and
        (eventually_all.2 fun i => eventually_lt_nhds (h1 i))))
    exact (hev.and eventually_mem_nhdsWithin).exists
  refine ⟨b, hb, hbb, hb0, ?_, fun q s ⟨t, ht⟩ => ⟨t - s, ?_⟩, fun z ⟨t, ht⟩ hz => ?_⟩
  · rw [show {q | ∃ t, g (Θ t q) < b} = ⋃ t, {q | g (Θ t q) < b} from by ext; simp]
    exact isOpen_iUnion fun t => isOpen_lt (hgc.comp (H.flow.continuous_time t)) continuous_const
  · rwa [← H.flow.map_add, sub_add_cancel]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    have h2 := (H.flow.monotone_height _).le_of_tendsto ((hgc.tendsto _).comp
      ((H.image_range i).subset ⟨z, hi, rfl⟩).2.2) t
    exact absurd (h2.trans_lt ht) (hba i).not_gt

omit [CompactSpace M] [T2Space M] in
/-- Two lifts on sets kept by the flow agree on an orbit as soon as they do at one point. -/
theorem eq_of_orbit (h : IsHeightFlow v g Θ) {θ : C(M, Circle)} {U V : Set M} {F G : M → ℝ}
    (hF : ContinuousOn F U) (hFθ : ∀ q ∈ U, Circle.exp (F q) = θ q) (hG : ContinuousOn G V)
    (hGθ : ∀ q ∈ V, Circle.exp (G q) = θ q) {q : M} (hU : ∀ t, Θ t q ∈ U) (hV : ∀ t, Θ t q ∈ V)
    {t : ℝ} (ht : F (Θ t q) = G (Θ t q)) : F q = G q := by
  have := congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
    (hF.comp_continuous (h.continuous_orbit q) hU) (hG.comp_continuous (h.continuous_orbit q) hV)
    (funext fun s => (hFθ _ (hU s)).trans (hGθ _ (hV s)).symm) t ht) 0
  simpa [h.map_zero] using this

variable {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}

/-- A diagram has a flow with saddle charts at the zeros on both sides of the surface. -/
theorem exists_sideFlows (D : BalancedDiagram γ) :
    ∃ (v : ∀ q : M, TangentSpace (𝓡∂ 3) q) (Θ : ℝ → M → M),
      Slides.IsSideFlow D.inclusion D.lower D.lowerZero v D.height Θ ∧
      Slides.IsSideFlow D.inclusion D.upper D.upperZero (fun q => -v q) (fun q => -D.height q)
        (fun t q => Θ (-t) q) ∧
      (∀ i, ∃ k Φ, IsSaddleChart v (D.lowerZero i) k Φ) ∧
      ∀ j, ∃ k Φ, IsSaddleChart (fun q => -v q) (D.upperZero j) k Φ := by
  obtain ⟨v, Θ, s, -, -, hv, hs, H, H'⟩ := D.exists_isSideFlow
  have hgl := D.isGradientLike
  have hU : IsOpen {q | |D.height q| < s} := isOpen_lt hgl.2.1.continuous.abs continuous_const
  refine ⟨v, Θ, H, H', fun i => ?_, fun j => ?_⟩
  · obtain ⟨Φ, hΦ, -⟩ := (hgl.2.2.2.2.1 i).1.exists_isSaddleChart (v := v) hU
      (hs _ ((hgl.2.2.2.1 _).2 (Or.inl (mem_range_self i)))) fun q hq => hv q (le_of_lt hq)
    exact ⟨0, Φ, hΦ⟩
  · obtain ⟨Φ, hΦ, -⟩ := (hgl.2.2.2.2.2.1 j).1.exists_isSaddleChart_neg (v := fun q => -v q) hU
      (hs _ ((hgl.2.2.2.1 _).2 (Or.inr (mem_range_self j))))
      fun q hq => congrArg Neg.neg (hv q (le_of_lt hq))
    exact ⟨2, Φ, hΦ⟩

variable {D : BalancedDiagram γ} {θ : C(M, Circle)} {P : D.Surface → ℤ}

/-- If the dual domain is zero, the map has a lift on the whole surface. -/
theorem exists_surface_lift {f g : D.Surface → ℝ} (hf : IsEndLift D θ (circleSet D.lower) f)
    (hg : IsEndLift D θ (circleSet D.upper) g)
    (hfg : ∀ z ∉ circleSet D.lower ∪ circleSet D.upper, f z = g z) :
    ∃ k : D.Surface → ℝ, Continuous k ∧ (∀ z, Circle.exp (k z) = θ (D.inclusion z)) ∧
      (∀ z ∉ circleSet D.lower, k z = 2 * π * f z) ∧
      ∀ z ∉ circleSet D.upper, k z = 2 * π * g z := by
  have hL : IsOpen (circleSet D.lower)ᶜ := (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (D.isCurveFamily_lower.continuous i)).isClosed).isOpen_compl
  have hU : IsOpen (circleSet D.upper)ᶜ := (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (D.isCurveFamily_upper.continuous i)).isClosed).isOpen_compl
  obtain ⟨k, hk, hkf, hkg⟩ := exists_glue hL hU (hf.1.const_smul (2 * π)) (hg.1.const_smul (2 * π))
    fun z hz hz' => congrArg ((2 * π) • ·) (hfg z fun h => h.elim hz hz')
  have hfin : (circleSet D.lower ∩ circleSet D.upper).Finite :=
    FloerAnalysis.finite_curves_inter D.isCurveFamily_lower D.isCurveFamily_upper D.transverse
  have hcompl : (circleSet D.lower ∩ circleSet D.upper)ᶜ =
      (circleSet D.lower)ᶜ ∪ (circleSet D.upper)ᶜ := compl_inter _ _
  obtain ⟨G, hG, hGθ, hGk⟩ := exists_lift_extend (E := ℂ)
    (by rw [Complex.rank_real_complex]; norm_num) hfin
    (fun z _ => ⟨chartAt ℂ z, mem_chart_source ℂ z⟩) (θ.continuous.comp D.isEmbedding.continuous)
    (hcompl ▸ hk) fun z hz => by
      rcases hcompl.subset hz with h | h
      · exact (congrArg _ (hkf z h)).trans (hf.2.1 z h)
      · exact (congrArg _ (hkg z h)).trans (hg.2.1 z h)
  exact ⟨G, hG, hGθ, fun z hz => (hGk z fun h => hz h.1).trans (hkf z hz),
    fun z hz => (hGk z fun h => hz h.2).trans (hkg z hz)⟩

/-- **A map with zero dual domain lifts to the line**, with value zero on the boundary. -/
theorem exists_lift_of_isDualDomain (hθ : ∀ q ∈ (𝓡∂ 3).boundary M, θ q = 1)
    (hP : IsDualDomain D θ P) (h0 : ∀ z ∉ circleSet D.lower ∪ circleSet D.upper, P z = 0) :
    ∃ h : C(M, ℝ), (∀ q, Circle.exp (h q) = θ q) ∧ ∀ q ∈ (𝓡∂ 3).boundary M, h q = 0 := by
  obtain ⟨f, g, hf, hg, hfg⟩ := hP
  obtain ⟨k, hk, hkθ, hkf, hkg⟩ := exists_surface_lift hf hg fun z hz => by
    have := hfg z hz
    rw [h0 z hz, Int.cast_zero] at this
    linarith
  obtain ⟨v, Θ, H, H', hsad, hsad'⟩ := exists_sideFlows D
  have hgc := H.flow.contMDiff_height.continuous
  -- lifts from the bottom and from the top, on the points that come from low levels
  have key : ∀ {d : ℕ} {c : Fin d → Circle → D.Surface} {a : Fin d → M}
      {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {l : M → ℝ} {Θ : ℝ → M → M},
      Slides.IsSideFlow D.inclusion c a v l Θ → ∃ (U : Set M) (F : M → ℝ) (b : ℝ), IsOpen U ∧
        -1 < b ∧ b < 0 ∧ (∀ q, q ∈ U ↔ ∃ t, l (Θ t q) < b) ∧ ContinuousOn F U ∧
        (∀ q ∈ U, Circle.exp (F q) = θ q) ∧ (∀ q ∈ (𝓡∂ 3).boundary M, q ∈ U → F q = 0) ∧
        (∀ z, D.inclusion z ∈ U → z ∉ circleSet c) ∧
        IsEndLift D θ (circleSet c) fun z => F (D.inclusion z) / (2 * π) := by
    intro d c a v l Θ H
    obtain ⟨b₀, hb₀, F, hF, hFθ, hFb⟩ := exists_lift_below H.flow θ hθ
    obtain ⟨b, hb, hbb, hb0, hU, -, hUz⟩ := exists_low_level H hb₀
    exact ⟨{q | ∃ t, l (Θ t q) < b}, F, b, hU, hb, hb0, fun q => Iff.rfl,
      hF.mono fun q ⟨t, ht⟩ => ⟨t, ht.trans hbb⟩, fun q ⟨t, ht⟩ => hFθ q t (ht.trans hbb),
      fun q hq ⟨t, ht⟩ => hFb q hq t (ht.trans hbb), hUz, isEndLift_of_below H hb₀ hF hFθ hFb⟩
  obtain ⟨U, F, b, hU, hb, hb0, hUiff, hF, hFθ, hFb, hUz, hFe⟩ := key H
  obtain ⟨V, G, c, hV, hc, hc0, hViff, hG, hGθ, hGb, hVz, hGe⟩ := key H'
  obtain ⟨K, hK, hKθ, hKk⟩ := exists_lift_crossingPart H θ hk hkθ
  set W := crossingPart v D.height Θ
  have hW : IsOpen W := isOpen_crossingPart H.flow
  have hUf : ∀ q ∈ U, ∀ s, Θ s q ∈ U := fun q hq s => by
    obtain ⟨t, ht⟩ := (hUiff q).1 hq
    exact (hUiff _).2 ⟨t - s, by rwa [← H.flow.map_add, sub_add_cancel]⟩
  have hVf : ∀ q ∈ V, ∀ s, Θ s q ∈ V := fun q hq s => by
    obtain ⟨t, ht⟩ := (hViff q).1 hq
    exact (hViff _).2 ⟨t + s, by rwa [← H.flow.map_add, neg_add_rev, neg_add_cancel_comm]⟩
  have hWf : ∀ q ∈ W, ∀ s, Θ s q ∈ W := fun q hq s => by
    obtain ⟨h1, h2, t, ht⟩ := hq
    exact ⟨(H.flow.mem_interior_iff s q).2 h1, H.flow.field_flow_ne_zero h2 s, t - s,
      by rwa [← H.flow.map_add, sub_add_cancel]⟩
  have hWz : ∀ q ∈ W, ∃ t z, D.inclusion z = Θ t q := fun q ⟨h1, _, t, ht⟩ => by
    obtain ⟨z, hz⟩ := D.range_inclusion.superset ⟨(H.flow.mem_interior_iff t q).2 h1, ht⟩
    exact ⟨t, z, hz⟩
  have hFK : ∀ q ∈ U, q ∈ W → F q = K q := fun q hq hq' => by
    obtain ⟨t, z, hz⟩ := hWz q hq'
    have hzL := hUz z (hz ▸ hUf q hq t)
    refine eq_of_orbit H.flow hF hFθ hK hKθ (hUf q hq) (hWf q hq') (t := t) ?_
    rw [← hz, hKk, hkf z hzL, ← hFe.eq hf D.lower_reaches hzL, mul_div_cancel₀ _ (by positivity)]
  have hGK : ∀ q ∈ V, q ∈ W → G q = K q := fun q hq hq' => by
    obtain ⟨t, z, hz⟩ := hWz q hq'
    have hzL := hVz z (hz ▸ hVf q hq t)
    refine eq_of_orbit H.flow hG hGθ hK hKθ (hVf q hq) (hWf q hq') (t := t) ?_
    rw [← hz, hKk, hkg z hzL, ← hGe.eq hg D.upper_reaches hzL, mul_div_cancel₀ _ (by positivity)]
  have hFG : ∀ q ∈ U, q ∈ V → F q = G q := fun q hq hq' => by
    by_cases hqb : q ∈ (𝓡∂ 3).boundary M
    · rw [hFb q hqb hq, hGb q hqb hq']
    · obtain ⟨t, ht⟩ := (hUiff q).1 hq
      obtain ⟨t', ht'⟩ := (hViff q).1 hq'
      have hqW : q ∈ W := by
        refine ⟨by rwa [← ModelWithCorners.compl_boundary], fun hv => ?_, ?_⟩
        · rw [H.flow.flow_of_eq_zero hv] at ht ht'
          linarith
        · exact mem_range_of_exists_le_of_exists_ge (hgc.comp (H.flow.continuous_orbit q))
            ⟨t, (ht.trans hb0).le⟩ ⟨-t', by linarith⟩
      rw [hFK q hq hqW, hGK q hq' hqW]
  obtain ⟨K₁, hK₁, hK₁F, hK₁G⟩ := exists_glue hU hV hF hG hFG
  obtain ⟨K₂, hK₂, hK₂K₁, hK₂K⟩ := exists_glue (hU.union hV) hW hK₁ hK fun q hq hq' => by
    rcases hq with hq | hq
    exacts [(hK₁F q hq).trans (hFK q hq hq'), (hK₁G q hq).trans (hGK q hq hq')]
  set Z := range D.lowerZero ∪ range D.upperZero
  have hcover : Zᶜ ⊆ U ∪ V ∪ W := fun q hq => by
    rcases le_total (D.height q) 0 with h | h
    · rcases exists_time_lt_or_mem_crossingPart H hsad (fun h => hq (Or.inl h)) h hb with h | h
      exacts [Or.inl (Or.inl ((hUiff q).2 h)), Or.inr h]
    · rcases exists_time_lt_or_mem_crossingPart H' hsad' (fun h => hq (Or.inr h)) (by linarith) hc
        with h | ⟨h1, h2, t, ht⟩
      exacts [Or.inl (Or.inr ((hViff q).2 h)),
        Or.inr ⟨h1, neg_ne_zero.1 h2, -t, neg_eq_zero.1 ht⟩]
  obtain ⟨L, hL, hLθ, hLK⟩ := exists_lift_extend (E := EuclideanSpace ℝ (Fin 3))
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
    ((finite_range _).union (finite_range _)) (Z := Z) (fun z hz => by
      rcases hz with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · obtain ⟨k, Φ, hΦ⟩ := hsad i
        exact ⟨Φ, hΦ.mem⟩
      · obtain ⟨k, Φ, hΦ⟩ := hsad' j
        exact ⟨Φ, hΦ.mem⟩) θ.continuous (hK₂.mono hcover) fun q hq => by
      rcases hcover hq with (h | h) | h
      · rw [hK₂K₁ q (Or.inl h), hK₁F q h, hFθ q h]
      · rw [hK₂K₁ q (Or.inr h), hK₁G q h, hGθ q h]
      · rw [hK₂K q h, hKθ q h]
  refine ⟨⟨L, hL⟩, hLθ, fun q hq => ?_⟩
  have hqZ : q ∉ Z := by
    have hq' : q ∉ (𝓡∂ 3).interior M := by rwa [← ModelWithCorners.compl_interior] at hq
    rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    exacts [hq' (H.mem_interior i), hq' (H'.mem_interior j)]
  show L q = 0
  rw [hLK q hqZ]
  rcases le_total (D.height q) 0 with h | h
  · have hqU := (hUiff q).2 (exists_time_lt_of_boundary H hq h hb)
    rw [hK₂K₁ q (Or.inl hqU), hK₁F q hqU, hFb q hq hqU]
  · have hqV := (hViff q).2 (exists_time_lt_of_boundary H' hq (by linarith) hc)
    rw [hK₂K₁ q (Or.inr hqV), hK₁G q hqV, hGb q hq hqV]

/-- **A map with zero dual domain is a square.** -/
theorem exists_sq_of_isDualDomain (hθ : ∀ q ∈ (𝓡∂ 3).boundary M, θ q = 1)
    (hP : IsDualDomain D θ P) (h0 : ∀ z ∉ circleSet D.lower ∪ circleSet D.upper, P z = 0) :
    ∃ η : C(M, Circle), (∀ q ∈ (𝓡∂ 3).boundary M, η q = 1) ∧ θ = η * η := by
  obtain ⟨h, hh, hb⟩ := exists_lift_of_isDualDomain hθ hP h0
  refine ⟨⟨fun q => Circle.exp (h q / 2), by fun_prop⟩, fun q hq => ?_, ?_⟩
  · show Circle.exp (h q / 2) = 1
    rw [hb q hq, zero_div, Circle.exp_zero]
  · ext1 q
    rw [← hh q]
    show Circle.exp (h q) = Circle.exp (h q / 2) * Circle.exp (h q / 2)
    rw [← Circle.exp_add, add_halves]

end FurtherNotions.SuturedTransfer
