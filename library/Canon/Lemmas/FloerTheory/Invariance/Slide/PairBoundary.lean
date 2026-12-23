/-
The boundary of the rectangles of a thin slide stays near the circles before it and the arc.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.SlideFarData
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinTranslates
import Canon.Lemmas.FloerTheory.Invariance.Slide.CircleArcs
import Canon.Lemmas.FloerAnalysis.BP.DiscTheorem

/-!
# The boundary of the rectangles of a thin slide

In a disc that shows the thin kept circle and the copy as horizontals, a vertical joins the
translate and the copy of a crossing.  It is the short arc of its circle: the long one meets the
thin family, or else the circle lies in the window and crosses the thin kept circle once, which a
plane curve does not.  For small parameters the thin kept and slid circles are near the two
circles before the slide and the arc.

## Main results

* `FloerTheory.Slide.exists_sideNhds`: short arcs about the crossings with the kept circle.
* `FloerTheory.Slide.vertical_subset_shortArc`: a vertical is a short arc.
* `FloerTheory.Slide.exists_thin_subset`: the thin circles are near the circles and the arc.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.HS FarFloer.Signs
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.Slide

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {K : Set S} {B : SlideFrame S d K}

omit [CompactSpace S] in
/-- **Short arcs about finitely many points of a family** in a given open set, apart from one
another, with neighbourhoods that meet the circle of the point in its arc only. -/
theorem exists_sideNhds {a : Fin d → Circle → S} (ha : IsCurveFamily a)
    {Z : Set S} (hZ : Z.Finite) {G : Set S} (hG : IsOpen G) (hZG : Z ⊆ G) :
    ∃ O : S → Set S, (∀ p ∈ Z, O p ∈ 𝓝 p) ∧
      ∀ p ∈ Z, ∀ i, p ∈ range (a i) → ∃ θ ε : ℝ,
        O p ∩ range (a i) ⊆ (fun s => a i (Circle.exp s)) '' Ioo (θ - ε) (θ + ε) ∧
        (fun s => a i (Circle.exp s)) '' Ioo (θ - ε) (θ + ε) ⊆ G ∧
        ∀ q ∈ Z, q ≠ p → Disjoint ((fun s => a i (Circle.exp s)) '' Ioo (θ - ε) (θ + ε)) (O q) := by
  obtain ⟨W, hW, hWd⟩ := hZ.t2_separation
  have hloc : ∀ p, ∃ O : Set S, p ∈ Z → (O ∈ 𝓝 p ∧ O ⊆ W p ∧ ∀ i, p ∈ range (a i) → ∃ θ ε : ℝ,
      O ∩ range (a i) ⊆ (fun s => a i (Circle.exp s)) '' Ioo (θ - ε) (θ + ε) ∧
      (fun s => a i (Circle.exp s)) '' Ioo (θ - ε) (θ + ε) ⊆ G ∩ W p) := by
    intro p
    by_cases hp : p ∈ Z
    swap
    · exact ⟨univ, fun h => absurd h hp⟩
    by_cases hi : ∃ i, p ∈ range (a i)
    swap
    · exact ⟨W p, fun _ => ⟨(hW p).2.mem_nhds (hW p).1, subset_rfl,
        fun i h => absurd ⟨i, h⟩ hi⟩⟩
    obtain ⟨i, u, hu⟩ := hi
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (((hG.inter (hW p).2).preimage ((ha.continuous i).comp Circle.exp.continuous)).mem_nhds
        (x := θ) (by simp only [mem_preimage, comp_apply, hu]; exact ⟨hZG hp, (hW p).1⟩))
    rw [Real.ball_eq_Ioo] at hball
    obtain ⟨O', hO', hpre⟩ :=
      ((ha.continuous i).isClosedEmbedding (ha.injective i)).isInducing.isOpen_iff.1
      (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _
        (isOpen_Ioo (a := θ - ε) (b := θ + ε)))
    have hpO : p ∈ O' := by
      rw [← hu, ← mem_preimage, hpre]
      exact ⟨θ, ⟨by linarith, by linarith⟩, rfl⟩
    refine ⟨O' ∩ W p, fun _ => ⟨(hO'.inter (hW p).2).mem_nhds ⟨hpO, (hW p).1⟩,
      inter_subset_right, fun j hj => ⟨θ, ε, ?_⟩⟩⟩
    obtain rfl : j = i := by_contra fun h => disjoint_left.1 (ha.disjoint h) hj ⟨_, hu⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨hv, v, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hpre.subset (mem_preimage.2 hv.1)
      exact ⟨s, hs, rfl⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact hball hs
  choose O hO using hloc
  refine ⟨O, fun p hp => (hO p hp).1, fun p hp i hi => ?_⟩
  obtain ⟨θ, ε, h1, h2⟩ := (hO p hp).2.2 i hi
  exact ⟨θ, ε, h1, h2.trans inter_subset_left, fun q hq hne =>
    ((hWd hp hq hne.symm).mono (h2.trans inter_subset_right) (hO q hq).2.1)⟩

omit [CompactSpace S] in
/-- The inverse of the chart is continuous on the image of the window. -/
theorem continuousOn_invFunOn_chart (B : SlideFrame S d K) :
    ContinuousOn (invFunOn B.chart B.window) (B.chart '' B.window) := by
  rw [continuousOn_open_iff (B.isDisc.isOpen_image B.isOpen_window B.window_subset)]
  intro t ht
  have e : B.chart '' B.window ∩ invFunOn B.chart B.window ⁻¹' t = B.chart '' (B.window ∩ t) := by
    have hinj := B.isDisc.injOn.mono B.window_subset
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hzt⟩
      exact ⟨z, ⟨hz, by rwa [mem_preimage, hinj.leftInvOn_invFunOn hz] at hzt⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzt⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, by rwa [mem_preimage, hinj.leftInvOn_invFunOn hz]⟩
  rw [e]
  exact B.isDisc.isOpen_image (B.isOpen_window.inter ht) (inter_subset_left.trans B.window_subset)

variable {ν η β : ℝ} {L : Finset ℝ} {φ : ℂ → S} {a : Fin d → Circle → S} {Kw : Set S}
  {circ : S → Fin d} {lo hi : S → ℝ} {V : S → Set S} {T T' : S → S}

/-- **A vertical from a translate to a copy is the short arc.** -/
theorem vertical_subset_shortArc (P : IsThinParam B ν η) (ha : IsCurveFamily a)
    (H : IsThinTranslates B ν η a Kw circ lo hi V T T')
    (hφ : BP.IsDisc φ (Ioo (-β) β ×ℂ Ioo (-1 : ℝ) 2))
    (hwin : MapsTo φ (Ioo (-β) β ×ℂ Ioo (-1 : ℝ) 2) (B.chart '' B.window))
    (hlow : ∀ z ∈ Ioo (-β) β ×ℂ Ioo (-1 : ℝ) 2, φ z ∈ circleSet a ↔ z.re ∈ L)
    (hupp : ∀ z ∈ Ioo (-β) β ×ℂ Ioo (-1 : ℝ) 2,
      φ z ∈ circleSet (thinFamily B ν η) ↔ z.im = 0 ∨ z.im = 1)
    (hends : ∀ y ∈ Ioo (-β) β, φ (y : ℂ) ∈ range (thinFamily B ν η B.kept))
    {x : ℝ} (hxI : x ∈ Ioo (-β) β) (hxL : x ∈ L) {p : S}
    (hp : p ∈ circleSet a ∩ range (B.coreCurve B.kept)) {i : Fin d}
    (hT : T p = φ x) (hT' : T' p = φ (x + Complex.I)) {θ ε : ℝ}
    (h₀ : T p ∈ (fun s => a i (Circle.exp s)) '' Ioo (θ - ε) (θ + ε))
    (h₁ : T' p ∈ (fun s => a i (Circle.exp s)) '' Ioo (θ - ε) (θ + ε))
    (hshort : (fun s => a i (Circle.exp s)) '' Ioo (θ - ε) (θ + ε) ⊆ B.chart '' B.window)
    (hfar : ∀ q ∈ circleSet a ∩ range (B.coreCurve B.kept), q ≠ p →
      T q ∉ (fun s => a i (Circle.exp s)) '' Ioo (θ - ε) (θ + ε)) :
    (fun t : ℝ => φ (x + t * Complex.I)) '' Icc 0 1 ⊆
      (fun s => a i (Circle.exp s)) '' Ioo (θ - ε) (θ + ε) := by
  set U := Ioo (-β) β ×ℂ Ioo (-1 : ℝ) 2
  have hv : ∀ t ∈ Ioo (-1 : ℝ) 2, (x : ℂ) + t * Complex.I ∈ U := fun t ht =>
    ⟨by simpa using hxI, by simpa using ht⟩
  set σ : ℝ → S := fun t => φ (x + t * Complex.I) with hσ
  have hσc : ContinuousOn σ (Ioo (-1) 2) :=
    hφ.contMDiffOn.continuousOn.comp (by fun_prop) hv
  have h01 : Icc (0 : ℝ) 1 ⊆ Ioo (-1) 2 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hσi : InjOn σ (Ioo (-1) 2) := fun t ht t' ht' h => by
    simpa using congrArg Complex.im (hφ.injOn (hv t ht) (hv t' ht') h)
  -- the vertical is on the circle of the crossing
  have h0e : σ 0 = T p := by simp [hσ, hT]
  have h1e : σ 1 = T' p := by simp [hσ, hT']
  obtain ⟨s₀, hs₀, hs₀e⟩ := h₀
  obtain ⟨s₁, hs₁, hs₁e⟩ := h₁
  have hσa : σ '' Ioo (-1) 2 ⊆ range (a i) := by
    rintro v hv'
    by_contra hvi
    obtain ⟨k, hk⟩ := mem_iUnion.1 (show v ∈ circleSet a by
      obtain ⟨t, ht, rfl⟩ := hv'
      exact (hlow _ (hv t ht)).2 (by simpa using hxL))
    obtain ⟨w, -, hwi, hwo⟩ := isPreconnected_closed_iff.1 (isPreconnected_Ioo.image _ hσc)
      (range (a i)) (⋃ j ∈ ({i}ᶜ : Set (Fin d)), range (a j))
      (isCompact_range (ha.continuous i)).isClosed
      ((toFinite _).isClosed_biUnion fun j _ => (isCompact_range (ha.continuous j)).isClosed)
      (by
        rintro _ ⟨t, ht, rfl⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 ((hlow _ (hv t ht)).2 (by simpa using hxL))
        by_cases h : j = i
        · exact Or.inl (h ▸ hj)
        · exact Or.inr (mem_biUnion h hj))
      ⟨σ 0, ⟨0, by norm_num, rfl⟩, h0e.symm ▸ ⟨_, hs₀e⟩⟩
      ⟨v, hv', mem_biUnion (fun h : k = i => hvi (h ▸ hk)) hk⟩
    obtain ⟨j, hji, hwj⟩ := mem_iUnion₂.1 hwo
    exact disjoint_left.1 (ha.disjoint hji) hwj hwi
  by_contra hne
  -- else the long arc is covered, so the circle lies in the window
  have hcover : ∀ u : Circle, u ∉ Circle.exp '' Ioo (θ - ε) (θ + ε) →
      a i u ∈ σ '' Icc 0 1 := fun u hu => by
    by_contra hu'
    exact hne (subset_shortArc_of_notMem (ha.continuous i) (ha.injective i) (hσc.mono h01)
      (hσi.mono h01) (fun t ht => hσa ⟨t, h01 ht, rfl⟩) ⟨s₀, hs₀, hs₀e.trans h0e.symm⟩
      ⟨s₁, hs₁, hs₁e.trans h1e.symm⟩ hu hu')
  have hin : ∀ u, a i u ∈ B.chart '' B.window := fun u => by
    by_cases hu : u ∈ Circle.exp '' Ioo (θ - ε) (θ + ε)
    · obtain ⟨s, hs, rfl⟩ := hu
      exact hshort ⟨s, hs, rfl⟩
    · obtain ⟨t, ht, he⟩ := hcover u hu
      exact he ▸ hwin (hv t (h01 ht))
  -- it crosses the thin kept circle only at the translate
  have honly : ∀ u, a i u ∈ range (thinFamily B ν η B.kept) → a i u = T p := fun u hu => by
    obtain ⟨q, hq, hqT⟩ := (H.bijOn B.kept B.kept_ne).surjOn
      ⟨mem_iUnion.2 ⟨i, u, rfl⟩, hu⟩
    by_cases hqp : q = p
    · rw [← hqT, hqp]
    exfalso
    have hu' : u ∉ Circle.exp '' Ioo (θ - ε) (θ + ε) := by
      rintro ⟨s, hs, rfl⟩
      exact hfar q hq hqp ⟨s, hs, hqT.symm⟩
    obtain ⟨t, ht, he⟩ := hcover u hu'
    have hthin : σ t ∈ circleSet (thinFamily B ν η) := he ▸ mem_iUnion.2 ⟨_, hu⟩
    rcases (hupp _ (hv t (h01 ht))).1 hthin with h | h <;> simp at h <;> subst h
    · exact hfar q hq hqp (hqT.trans (he.symm.trans h0e) ▸ ⟨s₀, hs₀, hs₀e⟩)
    · exact hfar q hq hqp (hqT.trans (he.symm.trans h1e) ▸ ⟨s₁, hs₁, hs₁e⟩)
  -- the form of that circle along it
  set l' := B.shape.keptLeft + η / 2 with hl'
  set r' := B.shape.keptRight + η / 2 with hr'
  have hlr : l' < r' := by linarith [B.shape.kept_lt]
  set F : S → ℝ := fun y => roundForm l' r' (invFunOn B.chart B.window y) with hF
  have hform : Continuous (roundForm l' r') := by unfold roundForm; fun_prop
  have hFc : ContinuousOn F (B.chart '' B.window) :=
    hform.comp_continuousOn (continuousOn_invFunOn_chart B)
  have hinj := B.isDisc.injOn.mono B.window_subset
  have hcirc : roundCircle l' r' ⊆ B.window := by
    rw [← range_roundCurve hlr]
    obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
    simp only [oldWidth, keptWidth] at b1 b2
    have := P.η_le
    have := P.η_pos
    exact B.range_roundCurve_subset_window hlr (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
      (Or.inr ⟨by linarith, by linarith⟩)
  have hkept : range (thinFamily B ν η B.kept) = B.chart '' roundCircle l' r' := by
    rw [thinFamily_kept, range_comp, range_roundCurve hlr]
  have hzero : ∀ y ∈ B.chart '' B.window, F y = 0 ↔ y ∈ range (thinFamily B ν η B.kept) := by
    rintro _ ⟨z, hz, rfl⟩
    simp only [hF, hinj.leftInvOn_invFunOn hz, hkept]
    exact ⟨fun h => ⟨z, h, rfl⟩, fun ⟨z', hz', e⟩ => hinj (hcirc hz') hz e ▸ hz'⟩
  -- its signs on the two sides of the translate along the vertical
  set ψ : ℂ → ℝ := fun w => F (φ w)
  set R := Ioo (-β) β ×ℂ Ioo (-1 : ℝ) 1
  have hRU : R ⊆ U := fun w hw => ⟨hw.1, hw.2.1, hw.2.2.trans (by norm_num)⟩
  have hψc : ContinuousOn ψ U := hFc.comp hφ.contMDiffOn.continuousOn hwin
  have hψ0 : ∀ w ∈ R, ψ w = 0 → w.im = 0 := fun w hw h => by
    rcases (hupp w (hRU hw)).1 (mem_iUnion.2 ⟨_, (hzero _ (hwin (hRU hw))).1 h⟩) with e | e
    · exact e
    · linarith [hw.2.2]
  set wp : ℂ := (x : ℂ) + (1 / 2 : ℝ) * Complex.I with hwp
  set wm : ℂ := (x : ℂ) + (-(1 / 2) : ℝ) * Complex.I with hwm
  have hwpR : wp ∈ R := ⟨by simpa [hwp] using hxI, by norm_num [hwp]⟩
  have hwmR : wm ∈ R := ⟨by simpa [hwm] using hxI, by norm_num [hwm]⟩
  have hside : ∀ {s : Set ℝ}, Convex ℝ s → s ⊆ Ioo (-1) 1 → (0 : ℝ) ∉ s → ∀ {v v' : ℂ},
      v ∈ Ioo (-β) β ×ℂ s → v' ∈ Ioo (-β) β ×ℂ s → 0 < ψ v * ψ v' := by
    intro s hs hss h0 v v' hv₁ hv₂
    have hsub : Ioo (-β) β ×ℂ s ⊆ R := fun w hw => ⟨hw.1, hss hw.2⟩
    have hconv : Convex ℝ (Ioo (-β) β ×ℂ s) :=
      ((convex_Ioo _ _).linear_preimage Complex.reLm).inter (hs.linear_preimage Complex.imLm)
    by_contra! h
    have hm : (0 : ℝ) ∈ uIcc (ψ v) (ψ v') := by
      rcases mul_nonpos_iff.1 h with ⟨c, e⟩ | ⟨c, e⟩
      · exact mem_uIcc.2 (Or.inr ⟨e, c⟩)
      · exact mem_uIcc.2 (Or.inl ⟨c, e⟩)
    obtain ⟨w, hw, hw0⟩ := (hconv.isPreconnected.image ψ
      (hψc.mono (hsub.trans hRU))).ordConnected.uIcc_subset (mem_image_of_mem _ hv₁)
        (mem_image_of_mem _ hv₂) hm
    exact h0 (hψ0 w (hsub hw) hw0 ▸ hw.2)
  have hsame : 0 < ψ wp * ψ wm := by
    have hne' : ∀ {w : ℂ}, w ∈ R → ∀ u, a i u = φ w → w.im ≠ 0 → a i u ≠ T p :=
      fun {w} hw u hu him h => him (by
        have := hφ.injOn (hRU hw) (hv 0 (by norm_num)) (hu.symm.trans (h.trans h0e.symm))
        simp [this])
    obtain ⟨up, hup⟩ := hσa ⟨1 / 2, by norm_num, rfl⟩
    obtain ⟨um, hum⟩ := hσa ⟨-(1 / 2), by norm_num, rfl⟩
    obtain ⟨u₀, hu₀⟩ := hσa ⟨0, by norm_num, rfl⟩
    have hF' : Continuous fun u => F (a i u) := hFc.comp_continuous (ha.continuous i) hin
    have hz : ∀ u, F (a i u) = 0 → u = u₀ := fun u h =>
      ha.injective i ((honly u ((hzero _ (hin u)).1 h)).trans (hu₀.trans h0e).symm)
    have := mul_pos_of_unique_zero hF' hz
      (fun h => hne' hwpR up hup (by simp [hwp]) ((congrArg _ h).trans (hu₀.trans h0e)))
      (fun h => hne' hwmR um hum (by simp [hwm]) ((congrArg _ h).trans (hu₀.trans h0e)))
    simpa only [hup, hum] using this
  -- but a circle has both signs at each of its points
  obtain ⟨z₀, hz₀, hz₀e⟩ : σ 0 ∈ B.chart '' roundCircle l' r' := by
    rw [← hkept, h0e]
    exact ((H.bijOn B.kept B.kept_ne).mapsTo hp).2
  have hopen : IsOpen (B.window ∩ B.chart ⁻¹' (φ '' R)) :=
    (B.isDisc.contMDiffOn.continuousOn.mono B.window_subset).isOpen_inter_preimage
      B.isOpen_window (hφ.isOpen_image (isOpen_Ioo.reProdIm isOpen_Ioo) hRU)
  set k : ℂ := (((l' + r') / 2 : ℝ) : ℂ)
  set γ : ℝ → ℂ := fun s => k + (1 + s : ℝ) * (z₀ - k)
  have hγ0 : γ 0 = z₀ := by simp [γ]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ((hopen.preimage (show Continuous γ by
    fun_prop)).mem_nhds (x := (0 : ℝ)) (by
    rw [mem_preimage, hγ0]
    exact ⟨hcirc hz₀, 0 + (x : ℂ), ⟨by simpa using hxI, by norm_num⟩, by simp [hz₀e, hσ]⟩))
  have hval : ∀ s, |s| < δ → ∃ w ∈ R, ψ w = ((r' - l') / 2) ^ 2 * ((1 + s) ^ 2 - 1) :=
      fun s hs => by
    obtain ⟨hsw, w, hw, hwe⟩ := hball (show s ∈ Metric.ball (0 : ℝ) δ by simpa using hs)
    refine ⟨w, hw, ?_⟩
    have h0 : roundForm l' r' z₀ = 0 := hz₀
    rw [roundForm_eq_norm, sub_eq_zero] at h0
    simp only [ψ, hF, hwe, hinj.leftInvOn_invFunOn hsw, roundForm_eq_norm, γ, k,
      add_sub_cancel_left,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h0 ⊢
    rw [h0]
    ring
  set s := min (δ / 2) (1 / 2) with hsdef
  have hs : 0 < s ∧ |s| < δ ∧ |-s| < δ ∧ s ≤ 1 / 2 := by
    have h1 : 0 < s := lt_min (by linarith) (by norm_num)
    have h2 := min_le_left (δ / 2) (1 / 2)
    refine ⟨h1, ?_, ?_, min_le_right _ _⟩ <;> simp only [abs_neg, abs_of_pos h1] <;>
      simp only [hsdef] <;> linarith
  obtain ⟨w₁, hw₁, e₁⟩ := hval s hs.2.1
  obtain ⟨w₂, hw₂, e₂⟩ := hval (-s) hs.2.2.1
  have hr2 : 0 < ((r' - l') / 2) ^ 2 := by
    have : 0 < r' - l' := by linarith
    positivity
  have hpos : 0 < ψ w₁ := e₁ ▸ mul_pos hr2 (by nlinarith [hs.1])
  have hneg : ψ w₂ < 0 := e₂ ▸ mul_neg_of_pos_of_neg hr2 (by nlinarith [hs.1, hs.2.2.2])
  have hw0 : ∀ {w : ℂ}, w ∈ R → ψ w ≠ 0 → 0 < ψ w * ψ wp := by
    intro w hw hne0
    have him : w.im ≠ 0 := fun e => hne0 ((hzero _ (hwin (hRU hw))).2 (by
      have hw' : w = (w.re : ℂ) := Complex.ext rfl (by simp [e])
      rw [hw']
      exact hends _ hw.1))
    rcases lt_or_gt_of_ne him with h | h
    · have h1 := hside (convex_Ioo (-1) 0) (fun t ht => ⟨ht.1, ht.2.trans one_pos⟩) (by simp)
        (v := w) (v' := wm) ⟨hw.1, hw.2.1, h⟩ ⟨hwmR.1, by norm_num [hwm]⟩
      by_contra! h2
      nlinarith [mul_pos h1 hsame, sq_nonneg (ψ wm),
        mul_nonneg (sq_nonneg (ψ wm)) (neg_nonneg.2 h2)]
    · exact hside (convex_Ioo 0 1) (fun t ht => ⟨by linarith [ht.1], ht.2⟩) (by simp)
        ⟨hw.1, h, hw.2.2⟩ ⟨hwpR.1, by norm_num [hwp]⟩
  nlinarith [mul_pos (hw0 hw₁ hpos.ne') (hw0 hw₂ hneg.ne), mul_neg_of_pos_of_neg hpos hneg,
    sq_nonneg (ψ wp)]

/-- **The thin kept and slid circles are near** the two circles before the slide and the arc. -/
theorem exists_thin_subset (B : SlideFrame S d K) {G : Set S} (hG : IsOpen G)
    (hkept : range (B.coreCurve B.kept) ⊆ G) (hslid : range (B.coreCurve B.slid) ⊆ G)
    (harc : B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft ⊆ G) :
    ∃ ν₀ > 0, ∀ ν ∈ Ioo 0 ν₀, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      range (thinFamily B ν η B.kept) ⊆ G ∧ range (thinFamily B ν η B.slid) ⊆ G := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  set U := B.window ∩ B.chart ⁻¹' G
  have hU : IsOpen U :=
    (B.isDisc.contMDiffOn.continuousOn.mono B.window_subset).isOpen_inter_preimage
      B.isOpen_window hG
  obtain ⟨ν₀, hν₀, hzone⟩ := exists_thinZone (B := B) hU fun z hz =>
    ⟨segment_subset_window B hz, harc ⟨z, hz, rfl⟩⟩
  refine ⟨ν₀, hν₀, fun ν hν => ?_⟩
  -- a nearby round circle is in `U`
  have near : ∀ (l r : ℝ → ℝ), Continuous l → Continuous r → (∀ u, roundCurve (l 0) (r 0) u ∈ U) →
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ u, roundCurve (l η) (r η) u ∈ U := fun l r hl hr h0 => by
    refine nhdsWithin_le_nhds ((isCompact_univ.eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ)) (P := fun η u => roundCurve (l η) (r η) u ∈ U) fun u _ => ?_).mono
      fun η h u => h u trivial)
    exact (show Continuous fun q : ℝ × Circle => roundCurve (l q.1) (r q.1) q.2 by
      unfold roundCurve; fun_prop).continuousAt.eventually_mem (hU.mem_nhds (h0 u))
  have hcore : ∀ {b c : ℝ} {l : Fin d}, range (B.coreCurve l) ⊆ G →
      range (B.coreCurve l) = B.chart '' roundCircle b c → b < c →
      b ∈ B.shape.axis (8 * B.δ) → c ∈ B.shape.axis (8 * B.δ) → ∀ u, roundCurve b c u ∈ U :=
    fun {b c l} hG' e hbc hb hc u => ⟨B.range_roundCurve_subset_window hbc hb hc ⟨u, rfl⟩,
      hG' (e.symm.subset ⟨_, roundForm_roundCurve b c u, rfl⟩)⟩
  have hK := hcore hkept (range_coreCurve_round (B := B)).2 B.shape.kept_lt
    (Or.inl (Or.inr ⟨by linarith, by linarith⟩)) (Or.inr ⟨by linarith, by linarith⟩)
  have hO := hcore hslid (range_coreCurve_round (B := B)).1 B.shape.old_lt
    (Or.inl (Or.inl ⟨by linarith, by linarith⟩)) (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
  filter_upwards [hzone ν hν,
    near (fun η => B.shape.keptLeft + η / 2) (fun η => B.shape.keptRight + η / 2) (by fun_prop)
      (by fun_prop) (by simpa using hK),
    near (fun η => B.shape.keptLeft - η) (fun η => B.shape.keptRight + η) (by fun_prop)
      (by fun_prop) (by simpa using hK),
    near (fun η => B.shape.oldLeft + η) (fun η => B.shape.oldRight + ν * η) (by fun_prop)
      (by fun_prop) (by simpa using hO)] with η ⟨P, hz⟩ h₁ h₂ h₃
  have := P.η_pos
  have := P.η_le
  have := mul_nonneg P.ν_pos.le P.η_pos.le
  refine ⟨?_, ?_⟩
  · rw [thinFamily_kept, range_comp]
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact (h₁ u).2
  · rw [thinFamily_slid, range_comp]
    rintro _ ⟨z, hzc, rfl⟩
    by_cases hzU : z ∈ U
    · exact hzU.2
    rcases (hz z hzU).1.1 hzc with h | h
    · rw [← range_roundCurve (by linarith)] at h
      obtain ⟨u, rfl⟩ := h
      exact (h₃ u).2
    · rw [← range_roundCurve (by linarith)] at h
      obtain ⟨u, rfl⟩ := h
      exact (h₂ u).2

end FloerTheory.Slide

end
