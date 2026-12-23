/-
Lemmas only: functions of a half slide vanish in the neck outside the band cores.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.PieceFree
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.LowerGlued
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.NeckRegions
import Canon.Lemmas.FloerAnalysis.HS.Collapse
import Canon.Lemmas.FloerAnalysis.HS.TranslateWindows
import Canon.Lemmas.FloerAnalysis.SpinClass.TurnFunctions
import Canon.Lemmas.Manifold.CircleExp

/-!
# The neck outside the band cores

Between the two cores the only curves of a half slide are the arcs and their waves.  Let a function
be constant off the curves, non-negative and zero at the neck marks.  Beyond an arc and its wave it
is then zero.  At a zero of the waves that is no vertex the values between them on the two sides are
opposite, so both are zero; along a half of the arc without vertices the jumps across it are those
next to this zero, so the function vanishes outside the band cores.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.crossCount_eq_of_mem`: passages at angles without vertices.
* `FloerTheory.BorderedUniqueness.Lower.exists_isCompact_joining_compact`: joining compact sets.
* `FloerTheory.BorderedUniqueness.Lower.exists_neckZone`: the annulus between the cores.
* `FloerTheory.BorderedUniqueness.Lower.exists_zero_beyond_arcs`: values beyond arcs and waves.
* `FloerTheory.BorderedUniqueness.Lower.eventually_eq_zero_neck`: zero outside the band cores.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Function Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Manifold3
open BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (bandCurve wave)
open FloerTheory.BorderedUniqueness.Cap
open FloerTheory.BorderedUniqueness.Glue (fixedSide left_symm_mem_fixedSide)
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- The passages are those at a near angle where neither end is. -/
theorem crossCount_eq_of_mem {A : Set Circle} (hA : IsPreconnected A) {s t : ℝ}
    (hs : Circle.exp s ∉ A) (ht : Circle.exp t ∉ A) {θ θ' : ℝ} (hθ : Circle.exp θ ∈ A)
    (hθ' : Circle.exp θ' ∈ A) : crossCount θ s t = crossCount θ' s t := by
  set F : Circle → ℤ := fun z => crossCount (Complex.arg z) s t with hF
  have hper : ∀ u, F (Circle.exp u) = crossCount u s t := fun u => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp u))
    simp only [hF]
    rw [hm]
    exact (SpinClass.crossCount_periodic s t).int_mul m u
  have hloc : ∀ z ∈ A, ∀ᶠ z' in 𝓝 z, F z' = F z := by
    intro z hz
    obtain ⟨u, rfl⟩ := Circle.exp_surjective z
    have hfl : ∀ a : ℝ, Circle.exp a ≠ Circle.exp u →
        ∀ᶠ v in 𝓝 u, ⌊(a - v) / (2 * π)⌋ = ⌊(a - u) / (2 * π)⌋ := fun a hau => by
      obtain ⟨N, d, hd, hl, hr⟩ := DomainBoundary.exists_floor_eventually a u
      have hne : Int.fract ((a - u) / (2 * π)) ≠ 0 := fun h0 => hau (by
        obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.1 h0
        refine Circle.exp_eq_exp.2 ⟨m, ?_⟩
        have : (2 : ℝ) * π ≠ 0 := by positivity
        field_simp at hm
        linarith)
      have h1 : (⌊(a - u) / (2 * π)⌋ : ℝ) < (a - u) / (2 * π) :=
        (Int.floor_le _).lt_of_ne fun h => hne (by rw [Int.fract, h, sub_self])
      have hc : ContinuousAt (fun v : ℝ => (a - v) / (2 * π)) u := by fun_prop
      filter_upwards [hc.eventually_mem (Ioo_mem_nhds h1 (Int.lt_floor_add_one _))] with v hv
      exact Int.floor_eq_iff.2 ⟨hv.1.le, hv.2⟩
    have h : ∀ᶠ v in 𝓝 u, F (Circle.exp v) = F (Circle.exp u) := by
      filter_upwards [hfl s fun h => hs (h ▸ hz), hfl t fun h => ht (h ▸ hz)] with v h1 h2
      rw [hper, hper, crossCount, crossCount, h1, h2]
    rw [← isLocalHomeomorph_circleExp.map_nhds_eq u, eventually_map]
    exact h
  rw [← hper θ, ← hper θ']
  exact hA.constant (fun z hz => (continuousAt_const.congr
    ((hloc z hz).mono fun _ h => h.symm)).continuousWithinAt) hθ hθ'

/-- **Joining a compact set.**  For a compact subset and finitely many points of an open set there
is a compact subset such that off a set that misses it a point of the first stays in the component
of those points that were in its component. -/
theorem exists_isCompact_joining_compact {S : Type*} [TopologicalSpace S] [T2Space S]
    [LocallyPathConnectedSpace S] [LocallyCompactSpace S] {T K₀ M : Set S} (hT : IsOpen T)
    (hK₀ : IsCompact K₀) (hK₀T : K₀ ⊆ T) (hM : M.Finite) (hMT : M ⊆ T) :
    ∃ K, IsCompact K ∧ K ⊆ T ∧ ∀ D, Disjoint D K → ∀ x ∈ K₀, ∀ m ∈ M,
      m ∈ connectedComponentIn T x → m ∈ connectedComponentIn (T \ D) x := by
  classical
  have hloc : ∀ x ∈ T, ∃ P : Set S, P ∈ 𝓝 x ∧ IsPreconnected P ∧ IsCompact (closure P) ∧
      closure P ⊆ T := fun x hx => by
    obtain ⟨N, hN, hNT, hNc⟩ := local_compact_nhds (hT.mem_nhds hx)
    obtain ⟨P, ⟨hP, hPc⟩, hPN⟩ := (path_connected_basis x).mem_iff.1 hN
    exact ⟨P, hP, hPc.isConnected.isPreconnected,
      hNc.of_isClosed_subset isClosed_closure (closure_minimal hPN hNc.isClosed),
      (closure_minimal hPN hNc.isClosed).trans hNT⟩
  choose! P hP hPp hPc hPT using hloc
  obtain ⟨C, hC, hcov⟩ := hK₀.elim_nhds_subcover P fun x hx => hP x (hK₀T hx)
  have hCT : (C : Set S) ⊆ T := fun x hx => hK₀T (hC x hx)
  obtain ⟨K, hKc, hKT, -, hjoin⟩ := HS.exists_isCompact_joining hT
    (C.finite_toSet.union hM) (union_subset hCT hMT)
  refine ⟨K ∪ ⋃ c ∈ C, closure (P c), hKc.union (C.isCompact_biUnion fun c hc => hPc c (hCT hc)),
    union_subset hKT (iUnion₂_subset fun c hc => hPT c (hCT hc)), fun D hD x hx m hm hxm => ?_⟩
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hcov hx)
  have hsub : closure (P c) ⊆ T \ D := fun z hz => ⟨hPT c (hCT hc) hz,
    fun hzD => disjoint_left.1 hD hzD (.inr (mem_iUnion₂.2 ⟨c, hc, hz⟩))⟩
  have hcP : c ∈ closure (P c) := subset_closure (mem_of_mem_nhds (hP c (hCT hc)))
  have h1 : c ∈ connectedComponentIn T x :=
    (hPp c (hCT hc)).closure.subset_connectedComponentIn (subset_closure hxc)
      (hPT c (hCT hc)) hcP
  have h2 : c ∈ connectedComponentIn (T \ D) x :=
    (hPp c (hCT hc)).closure.subset_connectedComponentIn (subset_closure hxc) hsub hcP
  rw [connectedComponentIn_eq h2]
  exact hjoin D (hD.mono_right subset_union_left) c (.inl hc) m (.inr hm)
    (by rwa [← connectedComponentIn_eq h1])

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- **The annulus between the cores**: it is on the fixed side and off the upper circles, the
lower circles in it are the arcs, and off these each of its points is joined to a neck mark. -/
theorem exists_neckZone {Q : Set (GluedSurface L H)}
    {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H} (hG : IsNeckBands L H Q G) :
    ∃ O : Set (GluedSurface L H), IsOpen O ∧ O ⊆ fixedSide L H ∧
      Disjoint O (circleSet (upperCircle L H)) ∧
      (interior (leftCore L H) ∪ interior (rightCore L H))ᶜ ⊆ O ∧
      neckMarks L H ⊆ O \ circleSet (lowerCircle L H) ∧
      (∀ k s, G k (s, 0) ∈ O → ∃ l, k = arcPlace L H l) ∧
      ∀ x ∈ O \ circleSet (lowerCircle L H), ∃ z ∈ neckMarks L H,
        z ∈ connectedComponentIn (O \ circleSet (lowerCircle L H)) x := by
  set O := left L H '' (L.endChart.symm '' (ball (0 : ℂ) (1 / 2) \ closedBall 0 (1 / 8))) with hOdef
  have hmem : ∀ {r : ℝ}, r ∈ Ioo (1 / 8 : ℝ) (1 / 2) → ∀ θ, neckAt L H r θ ∈ O := fun {r} hr θ => by
    have hn := norm_neckAt (θ := θ) (show 0 ≤ r by linarith [hr.1])
    refine ⟨_, ⟨_, ⟨mem_ball_zero_iff.2 (hn.trans_lt hr.2), fun h => ?_⟩, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff, hn] at h
    linarith [hr.1]
  have hex : ∀ p ∈ O, ∃ r ∈ Ioo (1 / 8 : ℝ) (1 / 2), ∃ θ ∈ Ioc (-(2 * π)) 0,
      neckAt L H r θ = p := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨hz1, hz2⟩ : ‖z‖ < 1 / 2 ∧ 1 / 8 < ‖z‖ :=
      ⟨mem_ball_zero_iff.1 hz.1, not_le.1 fun h => hz.2 (mem_closedBall_zero_iff.2 h)⟩
    have hθ := toIocMod_mem_Ioc Real.two_pi_pos (-(2 * π)) (Complex.arg z)
    rw [show -(2 * π) + 2 * π = 0 by ring] at hθ
    refine ⟨‖z‖, ⟨hz2, hz1⟩, _, hθ, congrArg (fun w => left L H (L.endChart.symm w)) ?_⟩
    have he : Circle.exp (toIocMod Real.two_pi_pos (-(2 * π)) (Complex.arg z)) =
        Circle.exp (Complex.arg z) := Circle.exp_eq_exp.2
      ⟨-toIocDiv Real.two_pi_pos (-(2 * π)) (Complex.arg z), by
        rw [toIocMod, zsmul_eq_mul]; push_cast; ring⟩
    have he' := congrArg (fun w : Circle => (w : ℂ)) he
    simp only [Circle.coe_exp] at he'
    rw [he', Complex.norm_mul_exp_arg_mul_I]
  have hO : IsOpen O := (left L H).isOpen_image_of_subset_source
    (L.endChart.symm.isOpen_image_of_subset_source (isOpen_ball.sdiff isClosed_closedBall)
      fun z hz => mem_endChart_target L ((mem_ball_zero_iff.1 hz.1).trans (by norm_num))) (by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_left_of_notMem L H (ρ := 1 / 8) (by norm_num) fun h => by
      rw [symm_mem_disc_iff L ((mem_ball_zero_iff.1 hz.1).trans (by norm_num)) (by norm_num)] at h
      exact hz.2 (mem_closedBall_zero_iff.2 h))
  refine ⟨O, hO, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨r, hr, θ, -, rfl⟩ := hex p hp
    have hn := norm_neckAt (θ := θ) (show 0 ≤ r by linarith [hr.1])
    exact left_symm_mem_fixedSide (by rw [hn]; linarith [hr.1]) (by rw [hn]; linarith [hr.2])
  · refine disjoint_left.2 fun p hp => ?_
    obtain ⟨r, hr, θ, -, rfl⟩ := hex p hp
    exact neckAt_notMem_upper L H ⟨hr.1, hr.2.le⟩ θ
  · intro p hp
    rcases exists_of_notMem_rightCore L H (fun h => hp (.inr h)) with
      ⟨x, hx, rfl⟩ | ⟨r, hr, θ, -, rfl⟩
    · refine absurd (Or.inl (interior_maximal ?_ ((left L H).isOpen_image_of_subset_source
        (isCompact_disc L (by norm_num)).isClosed.isOpen_compl fun y hy =>
          mem_left_of_notMem L H (ρ := 2 / 5) (by norm_num) hy) ⟨x, fun h => hx ?_, rfl⟩)) hp
      · exact image_mono fun y hy h => hy (image_mono
          (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))) h)
      · exact image_mono (closedBall_subset_ball (by norm_num)) h
    · exact hmem ⟨by linarith [hr.1], hr.2⟩ θ
  · intro z hz
    obtain ⟨θ, rfl, hoff⟩ := exists_of_mem_neckMarks L H hz
    exact ⟨hmem ⟨by norm_num, by norm_num⟩ θ, fun h => hoff (Or.inl h)⟩
  · intro k s hks
    obtain ⟨r, hr, θ, hθ, he⟩ := hex _ hks
    by_cases h : ∀ q, θ ≠ neckAngle L H q r
    · refine absurd ?_ (neckAt_notMem_lower L H ⟨hr.1, hr.2.le⟩ hθ h)
      exact mem_iUnion.2 ⟨_, (hG.core k).subset ⟨s, he.symm⟩⟩
    push Not at h
    obtain ⟨q, rfl⟩ := h
    refine ⟨W.reverse.matching q, (lowerIndex L H).injective ?_⟩
    rw [arcPlace, Equiv.apply_symm_apply]
    by_contra hne
    refine disjoint_left.1 ((lowerCircle_spec L H).2 hne) ((hG.core k).subset ⟨s, rfl⟩) ?_
    exact (range_gluedArcCircle L H _).symm ▸ (mem_gluedArc_iff L H _ _).2
      (.inr (.inr ⟨q, rfl, r, hr, he⟩))
  · intro x hx
    obtain ⟨r, hr, θ, hθ, rfl⟩ := hex x hx.1
    obtain ⟨f, hf, hfr, hfs⟩ := exists_between (fun q => (contDiff_neckAngle L H q).continuous)
      (neckAngle_mem L H) (neckAngle_strictAnti L H) hθ fun q hq => hx.2 (mem_iUnion.2
        ⟨.inr (W.reverse.matching q), (range_gluedArcCircle L H _).symm ▸
          (mem_gluedArc_iff L H _ _).2 (.inr (.inr ⟨q, rfl, r,
            ⟨by linarith [hr.1], by linarith [hr.2]⟩, hq ▸ rfl⟩))⟩)
    have hI : uIcc r (1 / 4) ⊆ Ioo (1 / 8 : ℝ) (1 / 2) :=
      ordConnected_Ioo.uIcc_subset hr ⟨by norm_num, by norm_num⟩
    have hset : (circleSet (lowerCircle L H) ∪ Oᶜ)ᶜ = O \ circleSet (lowerCircle L H) := by
      rw [compl_union, compl_compl, inter_comm]
      rfl
    have hmem' : neckAt L H (1 / 4) (f (1 / 4)) ∈
        connectedComponentIn (O \ circleSet (lowerCircle L H)) (neckAt L H r θ) :=
      (isPreconnected_uIcc.image (fun s => neckAt L H s (f s)) ((continuousOn_neckAt L H hf).mono
        fun s hs => ⟨by linarith [(hI hs).1], by linarith [(hI hs).2]⟩)).subset_connectedComponentIn
        ⟨r, left_mem_uIcc, by simp only [hfr]⟩
        (fun _ ⟨s, hs, hse⟩ => hse ▸ ⟨hmem (hI hs) _,
          neckAt_notMem_lower L H ⟨(hI hs).1, (hI hs).2.le⟩ (hfs s).1 (hfs s).2⟩)
        ⟨1 / 4, right_mem_uIcc, rfl⟩
    obtain ⟨z, hz, hzc⟩ := exists_mark_of_angle L H (X := Oᶜ)
      (fun s h => h (hmem ⟨by norm_num, by norm_num⟩ s)) (hfs (1 / 4)).1 (hfs (1 / 4)).2
    rw [hset, ← connectedComponentIn_eq hmem'] at hzc
    exact ⟨z, hz, hzc⟩

variable {Q : Set (GluedSurface L H)}
  {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H} (hG : IsNeckBands L H Q G)

include hG

/-- **Beyond the arcs and their waves.**  For small waves a function constant off curves that on
the fixed side are lower circles and waves, and zero at the neck marks, is zero outside both cores
beyond the two curves in a band and off the bands. -/
theorem exists_zero_beyond_arcs {κ : ℝ} (hκ : 0 < κ) :
    ∃ r > 0, r ≤ κ ∧ r ≤ 1 / 2 ∧ ∃ O : Set (GluedSurface L H), IsOpen O ∧ O ⊆ fixedSide L H ∧
      Disjoint O (circleSet (upperCircle L H)) ∧
      (∀ k s u u', |u| ≤ r → |u'| ≤ r → G k (s, u) ∉ leftCore L H ∪ rightCore L H →
        G k (s, u') ∈ O ∧ ∃ l, k = arcPlace L H l) ∧
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < r ∧ ∀ C : Set (GluedSurface L H), IsClosed C →
        (∀ p ∈ O, p ∈ C → p ∈ circleSet (lowerCircle L H) ∪ circleSet (bandCurve G (τ, 0))) →
        (∀ k s u u', |u| ≤ r → |u'| ≤ r → G k (s, u) ∉ leftCore L H ∪ rightCore L H →
          u' ≠ 0 → u' ≠ τ * Real.sin s → G k (s, u') ∉ C) ∧
        ∀ f : GluedSurface L H → ℤ,
          (∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u) →
          (∀ z ∈ neckMarks L H, f z = 0) →
          (∀ k s u u', |u| ≤ r → |u'| ≤ r → G k (s, u) ∉ leftCore L H ∪ rightCore L H →
            max 0 (τ * Real.sin s) < u' ∨ u' < min 0 (τ * Real.sin s) →
              f (G k (s, u')) = 0) ∧
          ∀ q ∉ leftCore L H ∪ rightCore L H,
            (∀ k s u, |u| < r → G k (s, u) ≠ q) → f q = 0 := by
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  have : T2Space (GluedSurface L H) := RiemannSurface.toT2Space
  have : LocallyCompactSpace (GluedSurface L H) := ChartedSpace.locallyCompactSpace ℂ _
  have : LocallyPathConnectedSpace (GluedSurface L H) :=
    ChartedSpace.locallyPathConnectedSpace ℂ _
  obtain ⟨O, hO, hOfix, hOup, hEO, hMO, hOarc, hmark⟩ := exists_neckZone hG
  set Λ := circleSet (lowerCircle L H) with hΛdef
  set E := (interior (leftCore L H) ∪ interior (rightCore L H))ᶜ with hEdef
  have hE : IsClosed E := (isOpen_interior.union isOpen_interior).isClosed_compl
  obtain ⟨KE, hKEc, hEKE, hKEO⟩ := exists_compact_between hE.isCompact hO hEO
  obtain ⟨r₁, hr₁, hmargin⟩ := hG.exists_margin hE isOpen_interior hEKE
  obtain ⟨r, hr, hrr₁, hrκ, hr2⟩ : ∃ r > 0, 2 * r ≤ r₁ ∧ r ≤ κ ∧ r ≤ 1 / 2 :=
    ⟨min (min (r₁ / 2) κ) (1 / 2), by positivity,
      by linarith [(min_le_left (min (r₁ / 2) κ) (1 / 2)).trans (min_le_left _ _)],
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  have hcol : ∀ k s u u', |u| ≤ r → |u'| ≤ r → G k (s, u) ∉ leftCore L H ∪ rightCore L H →
      G k (s, u') ∈ KE := fun k s u u' hu hu' h => by
    have huE : G k (s, u) ∈ E := fun h' => h (h'.imp (fun h' => interior_subset h')
      fun h' => interior_subset h')
    exact interior_subset (hmargin k s u u' (hu.trans (by linarith)) huE
      ((abs_sub _ _).trans (by linarith)))
  have hS := hG.bands.isBandSystem
  have hΛ : IsClosed Λ := isClosed_iUnion_of_finite fun a =>
    (isCompact_range ((lowerCircle_spec L H).1 a).isEmbedding.continuous).isClosed
  have hzero : ∀ k s, G k (s, 0) ∈ Λ := fun k s => mem_iUnion.2 ⟨_, (hG.core k).subset ⟨s, rfl⟩⟩
  have hheight : ∀ k s u, |u| < 1 → G k (s, u) ∈ Λ → u = 0 := by
    intro k s u hu h
    rw [hΛdef, ← circleSet_comp (lowerCircle L H) (lowerIndex L H)] at h
    obtain ⟨k', hk'⟩ := mem_iUnion.1 h
    obtain ⟨s', hs'⟩ := (hG.core k').superset hk'
    exact (hS.eq_of_apply_eq k' k (s', 0) (s, u) ⟨mem_univ _, by norm_num⟩
      ⟨mem_univ _, abs_lt.1 hu⟩ hs').2.1.symm
  -- the compact set off the bands and its joins to the marks
  set B := ⋃ k, G k '' (univ ×ˢ Ioo (-r) r) with hBdef
  have hB : IsOpen B := isOpen_iUnion fun k => hS.isOpen_image k _
    (isOpen_univ.prod isOpen_Ioo) fun p hp =>
      ⟨mem_univ _, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hΛB : Λ ⊆ B := fun p hp => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hp
    obtain ⟨k, rfl⟩ := (lowerIndex L H).surjective a
    obtain ⟨s, rfl⟩ := (hG.core k).superset ha
    exact mem_iUnion.2 ⟨k, (s, 0), ⟨mem_univ _, by simpa using hr⟩, rfl⟩
  obtain ⟨K, hKc, hKT, hjoin⟩ := exists_isCompact_joining_compact (hO.sdiff hΛ)
    (hKEc.diff hB) (fun p hp => ⟨hKEO hp.1, fun h => hp.2 (hΛB h)⟩)
    ((finite_range _).insert _ : (neckMarks L H).Finite) hMO
  choose τk hτk hτK using fun k => HS.exists_pos_forall_notMem (hG.bands.isBand k) hKc.isClosed
    fun s h => (hKT h).2 (hzero k s)
  refine ⟨r, hr, hrκ, hr2, O, hO, hOfix, hOup, fun k s u u' hu hu' h =>
    ⟨hKEO (hcol k s u u' hu hu' h),
      hOarc k s (hKEO (hcol k s u 0 hu (by simpa using hr.le) h))⟩, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    eventually_all.2 fun k => nhdsWithin_le_nhds (Iio_mem_nhds (hτk k)),
    nhdsWithin_le_nhds (Iio_mem_nhds hr)] with τ hτ0 hτk' hτr
  refine ⟨hτr, fun C hC hCO => ?_⟩
  have hτ0' : 0 < τ := hτ0
  have hv : |((τ, 0) : ℝ × ℝ).1| + |((τ, 0) : ℝ × ℝ).2| < 1 := by
    simp [abs_of_pos hτ0']; linarith [show τ < r from hτr]
  have hwave : ∀ s, wave (τ, 0) s = τ * Real.sin s := fun s => by simp [wave]
  have hw : ∀ s, |τ * Real.sin s| ≤ τ := fun s => by
    rw [abs_mul, abs_of_pos hτ0']
    exact mul_le_of_le_one_right hτ0'.le (Real.abs_sin_le_one s)
  have hoff : ∀ k s u u', |u| ≤ r → |u'| ≤ r → G k (s, u) ∉ leftCore L H ∪ rightCore L H →
      u' ≠ 0 → u' ≠ τ * Real.sin s → G k (s, u') ∉ C := by
    intro k s u u' hu hu' h h0 hw' hc
    rcases hCO _ (hKEO (hcol k s u u' hu hu' h)) hc with h' | h'
    · exact h0 (hheight k s u' (hu'.trans_lt (by linarith)) h')
    · obtain ⟨k', hk'⟩ := mem_iUnion.1 h'
      rw [hG.bands.range_bandCurve] at hk'
      obtain ⟨s', hs'⟩ := hk'
      obtain ⟨-, h2, m, hm⟩ := hS.eq_of_apply_eq k' k _ (s, u')
        ⟨mem_univ _, abs_lt.1 ((Isotopy.abs_wave_le _ s').trans_lt hv)⟩
        ⟨mem_univ _, abs_lt.1 (hu'.trans_lt (by linarith))⟩ hs'
      simp only at h2 hm
      refine hw' ?_
      rw [← h2, hwave, show s' = s + m * (2 * π) by linarith, Real.sin_add_int_mul_two_pi]
  refine ⟨hoff, fun f hf hM => ?_⟩
  have hCK : Disjoint C K := by
    refine disjoint_right.2 fun p hp hpC => ?_
    refine ((hCO p (hKT hp).1 hpC).resolve_left (hKT hp).2 |> fun h' => ?_)
    obtain ⟨k, hk⟩ := mem_iUnion.1 h'
    rw [hG.bands.range_bandCurve] at hk
    obtain ⟨s, rfl⟩ := hk
    exact hτK k s _ (by rw [hwave]; exact (hw s).trans_lt (hτk' k)) hp
  have hK₀ : ∀ x ∈ KE, x ∉ B → f x = 0 := fun x hx hxB => by
    obtain ⟨z, hz, hzx⟩ := hmark x ⟨hKEO hx, fun h => hxB (hΛB h)⟩
    have hz' := hjoin C hCK x ⟨hx, hxB⟩ z hz hzx
    rw [← hf x (connectedComponentIn_nonempty_iff.1 ⟨z, hz'⟩).2 z
      (connectedComponentIn_mono _ (fun p hp => hp.2) hz')]
    exact hM z hz
  have hfC : ContinuousOn f Cᶜ := fun y hy => (continuousAt_const.congr
    ((HS.eventually_eq_of_components hC hf hy).mono fun z hz => hz.symm)).continuousWithinAt
  refine ⟨fun k s u u' hu hu' h hcase => ?_, fun q hq hqB => hK₀ q ?_ ?_⟩
  · obtain ⟨e, he, hseg⟩ : ∃ e, |e| = r ∧
        ∀ x ∈ uIcc u' e, |x| ≤ r ∧ x ≠ 0 ∧ x ≠ τ * Real.sin s := by
      have h1 := abs_le.1 hu'
      have h2 := abs_le.1 (hw s)
      have hτr' : τ < r := hτr
      rcases hcase with hc | hc
      · obtain ⟨hc1, hc2⟩ := max_lt_iff.1 hc
        refine ⟨r, abs_of_pos hr, fun x hx => ?_⟩
        rw [uIcc_of_le h1.2] at hx
        exact ⟨abs_le.2 ⟨by linarith [hx.1], hx.2⟩, (hc1.trans_le hx.1).ne',
          (hc2.trans_le hx.1).ne'⟩
      · obtain ⟨hc1, hc2⟩ := lt_min_iff.1 hc
        refine ⟨-r, by rw [abs_neg, abs_of_pos hr], fun x hx => ?_⟩
        rw [uIcc_of_ge h1.1] at hx
        exact ⟨abs_le.2 ⟨hx.1, by linarith [hx.2]⟩, (hx.2.trans_lt hc1).ne,
          (hx.2.trans_lt hc2).ne⟩
    refine (eq_of_continuousOn_of_isPreconnected hfC
      (isPreconnected_uIcc.image _ ((hG.bands.isBand k).contMDiff.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn)
      (image_subset_iff.2 fun x hx =>
        hoff k s u x hu (hseg x hx).1 h (hseg x hx).2.1 (hseg x hx).2.2)
      ⟨u', left_mem_uIcc, rfl⟩ ⟨e, right_mem_uIcc, rfl⟩).trans ?_
    refine hK₀ _ (hcol k s u e hu he.le h) fun hB' => ?_
    obtain ⟨k', ⟨s', x⟩, ⟨-, hx⟩, heq⟩ := mem_iUnion.1 hB'
    have := (hS.eq_of_apply_eq k' k (s', x) (s, e)
      ⟨mem_univ _, by linarith [hx.1], by linarith [hx.2]⟩
      ⟨mem_univ _, abs_lt.1 (he.trans_lt (by linarith))⟩ heq).2.1
    simp only at this
    linarith [abs_lt.2 hx, congrArg abs this]
  · exact interior_subset (hEKE fun h => hq (h.imp (fun h => interior_subset h)
      fun h => interior_subset h))
  · intro hB'
    obtain ⟨k, ⟨s, u⟩, ⟨-, hu⟩, he⟩ := mem_iUnion.1 hB'
    exact hqB k s u (abs_lt.2 hu) he

/-- **Zero outside the band cores.**  Let `c` be curves that on the fixed side are lower circles.
For small waves a non-negative function constant off them, the waves and the upper circles that is
zero at the neck marks vanishes outside both band cores if the zero `θ₀` of the arcs is no vertex
of its edge along the waves and, for the halves of the arcs outside the band cores, there are
connected parameters of `c` without vertices of its edge along `c`. -/
theorem eventually_eq_zero_neck (hpos : ∀ k, Isotopy.IsPositiveAt (G k) 0) (i : Fin 2) {ρ κ : ℝ}
    (hρ : 0 ≤ ρ) (hκ : 0 < κ) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ c : Fin (L.genus + H.genus) → Circle → GluedSurface L H,
      IsCurveFamily c →
      (∀ p ∈ fixedSide L H, p ∈ circleSet c → p ∈ circleSet (lowerCircle L H)) →
      ∀ f : GluedSurface L H → ℤ,
        let C := circleSet c ∪ circleSet (bandCurve G (τ, 0)) ∪ circleSet (upperCircle L H)
        (∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u) →
        (∀ z ∈ neckMarks L H, f z = 0) → (∀ u ∉ C, 0 ≤ f u) →
      ∀ θ₀, (θ₀ = 0 ∨ θ₀ = π) →
      ∀ (x x' y y' : SymmetricProductSpace (GluedSurface L H) (L.genus + H.genus)),
        HS.HasEdgeJumps f (bandCurve G (τ, 0))
          (circleSet c ∪ circleSet (upperCircle L H)) x x' →
        (∀ l, G (arcPlace L H l) (θ₀, 0) ∉ points x ∧ G (arcPlace L H l) (θ₀, 0) ∉ points x') →
        HS.HasEdgeJumps f c
          (circleSet (bandCurve G (τ, 0)) ∪ circleSet (upperCircle L H)) y y' →
        (∀ l, ∃ A : Set Circle, IsPreconnected A ∧
          Disjoint (c (arcPlace L H l) '' A) {p | p ∈ points y ∨ p ∈ points y'} ∧
          ∀ s, (l = i ∧ s ∈ Ioo 0 π ∨ l ≠ i ∧ s ∈ Ioo π (2 * π)) →
            G (arcPlace L H l) (s, 0) ∈ fixedSide L H →
              G (arcPlace L H l) (s, 0) ∈ c (arcPlace L H l) '' A) →
        ∀ q ∉ leftBandCore L H G i ρ κ ∪ rightBandCore L H G i ρ κ, q ∉ C → f q = 0 := by
  classical
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  obtain ⟨r, hr, hrκ, hr2, O, hO, hOfix, hOup, hcol, hev⟩ := exists_zero_beyond_arcs hG hκ
  filter_upwards [hev, self_mem_nhdsWithin] with τ ⟨hτr, hτdata⟩ hτ0
    c hc hcfix f C hconst hM hnn θ₀ hθ₀ x x' y y' hwedge hwv hcedge hA q hq hqC
  have hτ0' : 0 < τ := hτ0
  have hτ1 : |τ| < 1 := by rw [abs_of_pos hτ0']; linarith
  have hv : |((τ, 0) : ℝ × ℝ).1| + |((τ, 0) : ℝ × ℝ).2| < 1 := by simpa using hτ1
  have hMf := hG.bands.isCurveFamily_bandCurve hv
  have hcl : ∀ {d : ℕ} {e : Fin d → Circle → GluedSurface L H}, IsCurveFamily e →
      IsClosed (circleSet e) :=
    fun he => isClosed_iUnion_of_finite fun l => (isCompact_range (he.continuous l)).isClosed
  have hup : IsClosed (circleSet (upperCircle L H)) := isClosed_iUnion_of_finite fun a =>
    (isCompact_range ((upperCircle_spec L H).1 a).isEmbedding.continuous).isClosed
  have hC : IsClosed C := ((hcl hc).union (hcl hMf)).union hup
  have hCO : ∀ p ∈ O, p ∈ C →
      p ∈ circleSet (lowerCircle L H) ∪ circleSet (bandCurve G (τ, 0)) := fun p hp h => by
    rcases h with (h | h) | h
    · exact .inl (hcfix p (hOfix hp) h)
    · exact .inr h
    · exact absurd h (disjoint_left.1 hOup hp)
  obtain ⟨hoff, hdata⟩ := hτdata C hC hCO
  obtain ⟨hbeyond, hrest⟩ := hdata f hconst hM
  have hfC : ContinuousOn f Cᶜ := fun z hz => (continuousAt_const.congr
    ((HS.eventually_eq_of_components hC hconst hz).mono fun _ h => h.symm)).continuousWithinAt
  have hS := hG.bands.isBandSystem
  have hband : ∀ k, Continuous (G k) := fun k => (hG.bands.isBand k).contMDiff.continuous
  have hw : ∀ s, |τ * Real.sin s| ≤ τ := fun s => by
    rw [abs_mul, abs_of_pos hτ0']
    exact mul_le_of_le_one_right hτ0'.le (Real.abs_sin_le_one s)
  by_cases hqband : ∃ k s u, |u| < r ∧ G k (s, u) = q
  swap
  · push Not at hqband
    exact hrest q (fun h => hq (h.imp (fun h => Or.inl h) fun h => Or.inl h)) hqband
  obtain ⟨k, s₀, u, hu, rfl⟩ := hqband
  have hqN : G k (s₀, u) ∉ leftCore L H ∪ rightCore L H := fun h =>
    hq (h.imp (fun h => Or.inl h) fun h => Or.inl h)
  obtain ⟨l, rfl⟩ := (hcol k s₀ u 0 hu.le (by simpa using hr.le) hqN).2
  obtain ⟨s, hs, he⟩ := (hS.periodic (arcPlace L H l) u).exists_mem_Ico₀ Real.two_pi_pos s₀
  rw [he] at hq hqC hqN ⊢
  -- the half of the arc
  have huκ : u ∈ Icc (-κ) κ := abs_le.1 (hu.le.trans hrκ)
  have hhalf : l = i ∧ s ∈ Ioo 0 π ∨ l ≠ i ∧ s ∈ Ioo π (2 * π) := by
    by_cases hl : l = i
    · subst hl
      refine .inl ⟨rfl, lt_of_le_of_ne hs.1 fun h0 => hq (.inr (.inr ?_)),
        not_le.1 fun h => hq (.inr (.inr ⟨(s, u), ⟨⟨by linarith, by linarith [hs.2]⟩, huκ⟩, rfl⟩))⟩
      refine ⟨(2 * π, u), ⟨⟨by linarith [Real.pi_pos], by linarith⟩, huκ⟩, ?_⟩
      rw [← h0]
      simpa using (hS.periodic (arcPlace L H l) u) 0
    · have hrev : l = Fin.rev i := by
        revert hl
        fin_cases l <;> fin_cases i <;> simp
      refine .inr ⟨hl, not_le.1 fun h => hq (.inl (.inr ?_)), hs.2⟩
      exact ⟨(s, u), ⟨⟨by linarith [hs.1], by linarith⟩, huκ⟩, by rw [hrev]⟩
  set g := G (arcPlace L H l) with hg
  have hsin : ∀ t, (l = i ∧ t ∈ Ioo 0 π ∨ l ≠ i ∧ t ∈ Ioo π (2 * π)) → τ * Real.sin t ≠ 0 := by
    rintro t (⟨-, ht⟩ | ⟨-, ht⟩)
    · exact (mul_pos hτ0' (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)).ne'
    · refine (mul_neg_of_pos_of_neg hτ0' ?_).ne
      have := Real.sin_pos_of_pos_of_lt_pi (show 0 < t - π by linarith [ht.1])
        (show t - π < π by linarith [ht.2])
      rw [Real.sin_sub_pi] at this
      linarith
  have hcu : ∀ t, Continuous fun x : ℝ => g (t, x) :=
    fun t => (hband _).comp (continuous_const.prodMk continuous_id)
  have hseg : ∀ t a b, (∀ x ∈ uIcc a b, |x| ≤ r ∧ x ≠ 0 ∧ x ≠ τ * Real.sin t) →
      ∀ v, |v| ≤ r → g (t, v) ∉ leftCore L H ∪ rightCore L H → f (g (t, a)) = f (g (t, b)) :=
    fun t a b h v hv' hvN => eq_of_continuousOn_of_isPreconnected hfC
      (isPreconnected_uIcc.image _ (hcu t).continuousOn)
      (image_subset_iff.2 fun x hx => hoff _ t v x hv' (h x hx).1 hvN (h x hx).2.1 (h x hx).2.2)
      ⟨a, left_mem_uIcc, rfl⟩ ⟨b, right_mem_uIcc, rfl⟩
  -- at the zero the middle values cancel
  set M := bandCurve G (τ, 0) (arcPlace L H l) with hMdef
  have hMt : ∀ t : ℝ, M (Circle.exp t) = g (t, τ * Real.sin t) := fun t => by
    simp only [M, hg, hG.bands.bandCurve_exp hv]
    simp [wave]
  have hsin0 : Real.sin θ₀ = 0 := by rcases hθ₀ with rfl | rfl <;> simp
  have hzeroN : g (θ₀, 0) ∉ leftCore L H ∪ rightCore L H := by
    obtain ⟨q', -, h0, hπ⟩ := hG.crossing l
    have h : ∀ p, g (θ₀, 0) = neckPoint L H p (1 / 4) →
        g (θ₀, 0) ∉ leftCore L H ∪ rightCore L H := fun p hp => by
      rw [hp, neckPoint]
      exact not_or.2 (neckAt_notMem_cores L H (r := 1 / 4) ⟨by norm_num, by norm_num⟩ _)
    rcases hθ₀ with rfl | rfl
    exacts [h _ h0, h _ hπ]
  have hNopen : IsOpen (leftCore L H ∪ rightCore L H)ᶜ :=
    ((isCompact_cores L H).1.union (isCompact_cores L H).2).isClosed.isOpen_compl
  have hnear : ∀ᶠ t in 𝓝[≠] θ₀, g (t, 0) ∉ leftCore L H ∪ rightCore L H ∧ Real.sin t ≠ 0 := by
    refine ((((hband _).comp (continuous_id.prodMk continuous_const)).continuousAt.eventually_mem
      (hNopen.mem_nhds hzeroN)).filter_mono nhdsWithin_le_nhds).and ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds θ₀ Real.pi_pos)] with t hne hball h0
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
    refine hne (sub_eq_zero.1 ((Real.sin_eq_zero_iff_of_lt_of_lt hball.1 hball.2).1 ?_))
    rw [Real.sin_sub, hsin0, h0]
    ring
  have hwaveoff : ∀ t, g (t, 0) ∉ leftCore L H ∪ rightCore L H → τ * Real.sin t ≠ 0 →
      M (Circle.exp t) ∉ circleSet c ∪ circleSet (upperCircle L H) := by
    intro t htN htw h
    rw [hMt] at h
    have hO' := (hcol _ t 0 (τ * Real.sin t) (by simpa using hr.le) ((hw t).trans hτr.le) htN).1
    rcases h with h | h
    · refine htw ?_
      have h' := hcfix _ (hOfix hO') h
      rw [← circleSet_comp (lowerCircle L H) (lowerIndex L H)] at h'
      obtain ⟨k', hk'⟩ := mem_iUnion.1 h'
      obtain ⟨s', hs'⟩ := (hG.core k').superset hk'
      exact (hS.eq_of_apply_eq k' (arcPlace L H l) (s', 0) (t, τ * Real.sin t)
        ⟨mem_univ _, by norm_num⟩
        ⟨mem_univ _, abs_lt.1 ((hw t).trans_lt (by linarith))⟩ hs').2.1.symm
    · exact disjoint_left.1 hOup hO' h
  obtain ⟨n, hn⟩ : ∃ n, ∀ᶠ t in 𝓝[≠] θ₀, HasJump f M t n := by
    obtain ⟨sx, sx', hsx, hsx', hjump⟩ := hwedge
    have hvert : ∀ (a : Fin (L.genus + H.genus) → ℝ) z,
        SymmetricProductSpace.mk (fun k => bandCurve G (τ, 0) k (Circle.exp (a k))) = z →
        g (θ₀, 0) ∉ points z → Circle.exp (a (arcPlace L H l)) ≠ Circle.exp θ₀ :=
      fun a z hz hnot h =>
      hnot (hz ▸ SymmetricProductSpace.mem_points_mk.2 ⟨arcPlace L H l, by
        rw [h, ← hMdef, hMt, hsin0, mul_zero]⟩)
    have h1 := hvert sx x hsx (hwv l).1
    have h2 := hvert sx' x' hsx' (hwv l).2
    obtain ⟨e, he0, hball⟩ := Metric.mem_nhds_iff.1
      (Circle.exp.continuous.continuousAt.preimage_mem_nhds
        ((isOpen_compl_singleton.inter isOpen_compl_singleton).mem_nhds
          (show Circle.exp θ₀ ∈ {Circle.exp (sx (arcPlace L H l))}ᶜ ∩
            {Circle.exp (sx' (arcPlace L H l))}ᶜ from ⟨Ne.symm h1, Ne.symm h2⟩)))
    refine ⟨crossCount θ₀ (sx (arcPlace L H l)) (sx' (arcPlace L H l)), ?_⟩
    filter_upwards [hnear, nhdsWithin_le_nhds (Metric.ball_mem_nhds θ₀ he0)] with t ht htb
    rw [← crossCount_eq_of_mem ((convex_ball θ₀ e).isPreconnected.image _
      Circle.exp.continuous.continuousOn) (fun ⟨v, hv', h⟩ => (hball hv').1 h)
      (fun ⟨v, hv', h⟩ => (hball hv').2 h) ⟨t, htb, rfl⟩ ⟨θ₀, Metric.mem_ball_self he0, rfl⟩]
    exact hjump _ t (hwaveoff t ht.1 (mul_ne_zero hτ0'.ne' ht.2))
  -- the value between the curves next to the zero
  have hside : ∀ t, g (t, 0) ∉ leftCore L H ∪ rightCore L H → HasJump f M t n →
      τ * Real.sin t ≠ 0 →
      n = if 0 < τ * Real.sin t then -f (g (t, τ * Real.sin t / 2))
        else f (g (t, τ * Real.sin t / 2)) := by
    intro t htN hjt hne
    set w := τ * Real.sin t with hwt
    have hwr := abs_le.1 (hw t)
    have h0r : |(0 : ℝ)| ≤ r := by simpa using hr.le
    have hloc : ∀ᶠ z in 𝓝 (M (Circle.exp t)), z ∈ C → z ∈ range M := by
      have hothers : IsClosed (⋃ k, ⋃ _ : k ≠ arcPlace L H l, range (bandCurve G (τ, 0) k)) :=
        isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ =>
          (isCompact_range (hMf.continuous k)).isClosed
      have hnot : M (Circle.exp t) ∉ ⋃ k, ⋃ _ : k ≠ arcPlace L H l,
          range (bandCurve G (τ, 0) k) := fun h => by
        obtain ⟨k, hk, hm⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hMf.disjoint hk) hm (mem_range_self _)
      filter_upwards [(((hcl hc).union hup).union hothers).isOpen_compl.mem_nhds
        (show M (Circle.exp t) ∈ _ from fun h => h.elim (hwaveoff t htN hne) hnot)] with z hz hzC
      rcases hzC with (h | h) | h
      · exact absurd (.inl (.inl h)) hz
      · obtain ⟨k, hk⟩ := mem_iUnion.1 h
        by_cases hkl : k = arcPlace L H l
        · exact (congrArg (fun k => range (bandCurve G (τ, 0) k)) hkl).subset hk
        · exact absurd (.inr (mem_iUnion₂.2 ⟨k, hkl, hk⟩)) hz
      · exact absurd (.inl (.inr h)) hz
    have hcolumn : ∀ {r' : ℝ}, 0 < r' → (∀ v ∈ Icc (-r') r', v ≠ 0 → g (t, w + v) ∉ C) →
        f (g (t, w + r')) - f (g (t, w - r')) = n := fun {r'} h1 h2 =>
      sub_eq_of_band_column (hG.bands.isBand _) (hpos _) hC hconst (hMf.injective _)
        (hMf.contMDiff _) (hMf.velocity_ne_zero _) (h := fun t => τ * Real.sin t)
        ((Real.hasDerivAt_sin t).const_mul τ) (Eventually.of_forall hMt)
        ((hw t).trans_lt (by linarith)) hjt hloc h1 h2
    have hτr2 : τ + τ / 2 ≤ 1 := by linarith
    rcases lt_or_gt_of_ne hne with hneg | hpos'
    · obtain ⟨d, hd, hd1, hd2⟩ : ∃ d > 0, d ≤ -w / 2 ∧ d ≤ r - τ :=
        ⟨min (-w / 2) (r - τ), lt_min (by linarith) (by linarith), min_le_left _ _,
          min_le_right _ _⟩
      have h := hcolumn (r' := d) hd fun v hv' hv0 => hoff _ t 0 _ h0r
        (by rw [abs_le]; constructor <;> linarith [hv'.1, hv'.2]) htN
        (by linarith [hv'.2]) fun e => hv0 (by linarith)
      rw [hbeyond _ t 0 (w - d) h0r (by rw [abs_le]; constructor <;> linarith) htN
        (Or.inr (lt_min (by linarith) (by linarith))), sub_zero] at h
      rw [if_neg (not_lt.2 hneg.le), ← h]
      refine hseg t _ _ (fun z hz => ?_) 0 h0r htN
      rw [uIcc_comm] at hz
      refine ⟨abs_le.2 ⟨?_, ?_⟩, (hz.2.trans_lt (max_lt (by linarith) (by linarith))).ne, ?_⟩
      · linarith [(le_min (by linarith : w ≤ w / 2) (by linarith : w ≤ w + d)).trans hz.1]
      · linarith [hz.2.trans (max_le (by linarith : w / 2 ≤ 0) (by linarith : w + d ≤ 0))]
      · exact (lt_of_lt_of_le (lt_min (by linarith) (by linarith)) hz.1).ne'
    · obtain ⟨d, hd, hd1, hd2⟩ : ∃ d > 0, d ≤ w / 2 ∧ d ≤ r - τ :=
        ⟨min (w / 2) (r - τ), lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
      have h := hcolumn (r' := d) hd fun v hv' hv0 => hoff _ t 0 _ h0r
        (by rw [abs_le]; constructor <;> linarith [hv'.1, hv'.2]) htN
        (by linarith [hv'.1]) fun e => hv0 (by linarith)
      rw [hbeyond _ t 0 (w + d) h0r (by rw [abs_le]; constructor <;> linarith) htN
        (Or.inl (max_lt (by linarith) (by linarith))), zero_sub] at h
      rw [if_pos hpos', ← h, neg_inj]
      refine hseg t _ _ (fun z hz => ?_) 0 h0r htN
      rw [uIcc_comm] at hz
      refine ⟨abs_le.2 ⟨?_, ?_⟩,
        ((lt_min (by linarith) (by linarith)).trans_le hz.1).ne',
        (hz.2.trans_lt (max_lt (by linarith) (by linarith))).ne⟩
      · linarith [(le_min (by linarith : 0 ≤ w / 2) (by linarith : 0 ≤ w - d)).trans hz.1]
      · linarith [hz.2.trans (max_le (by linarith : w / 2 ≤ w) (by linarith : w - d ≤ w))]
  have hmid : ∀ᶠ t in 𝓝[≠] θ₀, g (t, 0) ∉ leftCore L H ∪ rightCore L H ∧
      τ * Real.sin t ≠ 0 ∧ f (g (t, τ * Real.sin t / 2)) = 0 := by
    have hall := hnear.and hn
    have hposM : ∀ t, g (t, 0) ∉ leftCore L H ∪ rightCore L H → τ * Real.sin t ≠ 0 →
        0 ≤ f (g (t, τ * Real.sin t / 2)) := fun t ht hne =>
      hnn _ (hoff _ t 0 _ (by simpa using hr.le) (by
        have := abs_le.1 (hw t)
        rw [abs_le]
        constructor <;> linarith) ht (by simpa using hne) fun e => hne (by linarith))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hall
    obtain ⟨e, he0, hall⟩ := hall
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨min e π, lt_min he0 Real.pi_pos, fun t ht hne => ?_⟩
    rw [lt_min_iff, Real.dist_eq] at ht
    obtain ⟨⟨htN, hts⟩, htj⟩ := hall (by rw [Real.dist_eq]; exact ht.1) hne
    have hne' : θ₀ - (t - θ₀) ≠ θ₀ := fun h => hne (show t = θ₀ by linarith)
    obtain ⟨⟨hmN, hms⟩, hmj⟩ := hall
      (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg]; exact ht.1) hne'
    have hneg : Real.sin (θ₀ - (t - θ₀)) = -Real.sin t := by
      have hc : Real.cos θ₀ * Real.cos θ₀ = 1 := by
        have := Real.sin_sq_add_cos_sq θ₀
        rw [hsin0] at this
        linarith [sq (Real.cos θ₀)]
      rw [show θ₀ - (t - θ₀) = (θ₀ + θ₀) - t by ring, Real.sin_sub, Real.sin_add, Real.cos_add,
        hsin0, hc]
      ring
    have e1 := hside t htN htj (mul_ne_zero hτ0'.ne' hts)
    have e2 := hside _ hmN hmj (mul_ne_zero hτ0'.ne' hms)
    have p1 := hposM t htN (mul_ne_zero hτ0'.ne' hts)
    have p2 := hposM _ hmN (mul_ne_zero hτ0'.ne' hms)
    refine ⟨htN, mul_ne_zero hτ0'.ne' hts, ?_⟩
    simp only [hneg, mul_neg, neg_pos] at e2
    rw [hneg, mul_neg] at p2
    rcases lt_or_gt_of_ne (mul_ne_zero hτ0'.ne' hts) with h | h
    · rw [if_neg (not_lt.2 h.le)] at e1
      rw [if_pos h] at e2
      linarith
    · rw [if_pos h] at e1
      rw [if_neg (not_lt.2 h.le)] at e2
      linarith
  -- a point of the same half next to the zero
  obtain ⟨t₁, ht₁, ht₁near⟩ : ∃ t₁, (l = i ∧ t₁ ∈ Ioo 0 π ∨ l ≠ i ∧ t₁ ∈ Ioo π (2 * π)) ∧
      ∃ t, (∀ x, g (x + (t₁ - t), 0) = g (x, 0)) ∧ ∀ᶠ t' in 𝓝 t,
        g (t', 0) ∉ leftCore L H ∪ rightCore L H ∧
        τ * Real.sin t' ≠ 0 ∧ f (g (t', τ * Real.sin t' / 2)) = 0 := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmid
    obtain ⟨e₀, he₀, hmid⟩ := hmid
    obtain ⟨e, he, hee, heπ⟩ : ∃ e > 0, e < e₀ ∧ e < π :=
      ⟨min e₀ π / 2, by positivity, by linarith [min_le_left e₀ π, lt_min he₀ Real.pi_pos],
        by linarith [min_le_right e₀ π, lt_min he₀ Real.pi_pos]⟩
    have hgood : ∀ σ : ℝ, (σ = e ∨ σ = -e) → ∀ᶠ t' in 𝓝 (θ₀ + σ),
        g (t', 0) ∉ leftCore L H ∪ rightCore L H ∧ τ * Real.sin t' ≠ 0 ∧
          f (g (t', τ * Real.sin t' / 2)) = 0 := fun σ hσ => by
      have habs : |σ| = e := by rcases hσ with rfl | rfl <;> simp [abs_of_pos he]
      filter_upwards [isOpen_ne.mem_nhds (show θ₀ + σ ≠ θ₀ from fun h => by
          rw [add_eq_left] at h; rw [h, abs_zero] at habs; exact he.ne habs),
        (continuous_id.sub continuous_const).abs.continuousAt.eventually_lt continuousAt_const
          (show |θ₀ + σ - θ₀| < e₀ by rwa [add_sub_cancel_left, habs])] with t' h1 h2
      exact hmid (by rw [Real.dist_eq]; exact h2) h1
    have hper : ∀ t x, g (x + (t + 2 * π - t), 0) = g (x, 0) := fun t x => by
      rw [add_sub_cancel_left]; exact hS.periodic _ 0 x
    have hid : ∀ t x, g (x + (t - t), 0) = g (x, 0) := fun t x => by rw [sub_self, add_zero]
    rcases hhalf with ⟨hl, -⟩ | ⟨hl, -⟩ <;> rcases hθ₀ with rfl | rfl
    · exact ⟨0 + e, .inl ⟨hl, by linarith, by linarith⟩, _, hid _, hgood e (.inl rfl)⟩
    · exact ⟨π + -e, .inl ⟨hl, by linarith, by linarith⟩, _, hid _, hgood (-e) (.inr rfl)⟩
    · exact ⟨0 + -e + 2 * π, .inr ⟨hl, by linarith, by linarith⟩, _, hper _,
        hgood (-e) (.inr rfl)⟩
    · exact ⟨π + e, .inr ⟨hl, by linarith, by linarith⟩, _, hid _, hgood e (.inl rfl)⟩
  obtain ⟨t, hshift, htgood⟩ := ht₁near
  have ht₁eq : g (t₁, 0) = g (t, 0) := by rw [← hshift t, add_sub_cancel]
  obtain ⟨htN, htw, -⟩ := htgood.self_of_nhds
  obtain ⟨A, hAp, hAd, hAmem⟩ := hA l
  have hhalf₁ : ∀ᶠ t' in 𝓝 t, l = i ∧ t' + (t₁ - t) ∈ Ioo 0 π ∨
      l ≠ i ∧ t' + (t₁ - t) ∈ Ioo π (2 * π) := by
    have hc' : Tendsto (fun t' => t' + (t₁ - t)) (𝓝 t) (𝓝 t₁) := by
      simpa using (continuous_id.add continuous_const).tendsto (x := t)
        (f := fun t' : ℝ => t' + (t₁ - t))
    rcases ht₁ with ⟨hl, h⟩ | ⟨hl, h⟩
    · exact (hc'.eventually (Ioo_mem_nhds h.1 h.2)).mono fun x hx => .inl ⟨hl, hx⟩
    · exact (hc'.eventually (Ioo_mem_nhds h.1 h.2)).mono fun x hx => .inr ⟨hl, hx⟩
  -- near that point the function is zero
  have hzero₁ : ∀ᶠ z in 𝓝 (g (t, 0)), z ∉ C → f z = 0 := by
    obtain ⟨e, he, hgood⟩ := Metric.eventually_nhds_iff.1 (htgood.and hhalf₁)
    have hopen : IsOpen (g '' (Ioo (t - e) (t + e) ×ˢ Ioo (-r) r)) := hS.isOpen_image _ _
      (isOpen_Ioo.prod isOpen_Ioo) fun p hp =>
        ⟨mem_univ _, by linarith [hp.2.1], by linarith [hp.2.2]⟩
    filter_upwards [hopen.mem_nhds ⟨(t, 0), ⟨⟨by linarith, by linarith⟩, by simpa using hr⟩, rfl⟩]
      with z hz hzC
    obtain ⟨⟨t', v⟩, ⟨ht', hv'⟩, rfl⟩ := hz
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hgood (y := t')
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht'.1, ht'.2])
    have hvr : |v| ≤ r := (abs_lt.2 hv').le
    have h0r : |(0 : ℝ)| ≤ r := by simpa using hr.le
    rcases lt_or_ge (max 0 (τ * Real.sin t')) v with h | h
    · exact hbeyond _ t' 0 v h0r hvr h1 (.inl h)
    rcases lt_or_ge v (min 0 (τ * Real.sin t')) with h' | h'
    · exact hbeyond _ t' 0 v h0r hvr h1 (.inr h')
    have hne0 : v ≠ 0 := by
      rintro rfl
      refine hzC (.inl (.inl ?_))
      have hmem : g (t', 0) ∈ fixedSide L H := hOfix (hcol _ t' 0 0 h0r h0r h1).1
      obtain ⟨a, -, hae⟩ := hAmem _ h4
        ((congrArg (· ∈ fixedSide L H) (hshift t')).mpr hmem)
      exact mem_iUnion.2 ⟨arcPlace L H l, a, hae.trans (hshift t')⟩
    have hnew : v ≠ τ * Real.sin t' := by
      rintro rfl
      exact hzC (.inl (.inr (mem_iUnion.2 ⟨arcPlace L H l, Circle.exp t', hMt t'⟩)))
    rw [← h3]
    refine hseg t' v _ (fun z hz => ?_) 0 h0r h1
    rcases lt_or_gt_of_ne h2 with hneg | hpos'
    · rw [max_eq_left hneg.le] at h
      rw [min_eq_right hneg.le] at h'
      have hv0 := lt_of_le_of_ne h hne0
      have hvw := lt_of_le_of_ne h' hnew.symm
      have hlo : τ * Real.sin t' < z := (lt_min hvw (by linarith)).trans_le hz.1
      have hhi : z < 0 := hz.2.trans_lt (max_lt hv0 (by linarith))
      have := (abs_le.1 (hw t')).1
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, hhi.ne, hlo.ne'⟩
    · rw [max_eq_right hpos'.le] at h
      rw [min_eq_left hpos'.le] at h'
      have hv0 := lt_of_le_of_ne h' hne0.symm
      have hvw := lt_of_le_of_ne h hnew
      have hlo : 0 < z := (lt_min hv0 (by linarith)).trans_le hz.1
      have hhi : z < τ * Real.sin t' := hz.2.trans_lt (max_lt hvw (by linarith))
      have := (abs_le.1 (hw t')).2
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, hlo.ne', hhi.ne⟩
  -- along the half the jumps agree
  have h0r : |(0 : ℝ)| ≤ r := by simpa using hr.le
  have hsO : g (s, 0) ∈ O := (hcol _ s u 0 hu.le h0r hqN).1
  have ht₁O : g (t₁, 0) ∈ O := by rw [ht₁eq]; exact (hcol _ t 0 0 h0r h0r htN).1
  obtain ⟨a, ha, hae⟩ := hAmem t₁ ht₁ (hOfix ht₁O)
  obtain ⟨b, hb, hbe⟩ := hAmem s hhalf (hOfix hsO)
  obtain ⟨α, rfl⟩ := Circle.exp_surjective a
  obtain ⟨β, rfl⟩ := Circle.exp_surjective b
  have hother : ∀ σ v, |v| ≤ r → g (σ, v) ∉ leftCore L H ∪ rightCore L H →
      τ * Real.sin σ ≠ 0 →
      g (σ, 0) ∉ circleSet (bandCurve G (τ, 0)) ∪ circleSet (upperCircle L H) := by
    intro σ v hv' hσN hσw h
    have hO' := (hcol _ σ v 0 hv' h0r hσN).1
    rcases h with h | h
    · obtain ⟨k', hk'⟩ := mem_iUnion.1 h
      rw [hG.bands.range_bandCurve] at hk'
      obtain ⟨s', hs'⟩ := hk'
      obtain ⟨-, h2, m, hm⟩ := hS.eq_of_apply_eq k' (arcPlace L H l) _ (σ, 0)
        ⟨mem_univ _, abs_lt.1 ((Isotopy.abs_wave_le _ s').trans_lt hv)⟩
        ⟨mem_univ _, by norm_num⟩ hs'
      simp only at h2 hm
      refine hσw ?_
      rw [← h2, show s' = σ + m * (2 * π) by linarith]
      simp [wave, Real.sin_add_int_mul_two_pi]
    · exact disjoint_left.1 hOup hO' h
  have hαC' : c (arcPlace L H l) (Circle.exp α) ∉
      circleSet (bandCurve G (τ, 0)) ∪ circleSet (upperCircle L H) := by
    rw [hae.trans ht₁eq]
    exact hother t 0 h0r htN htw
  have hβC' : c (arcPlace L H l) (Circle.exp β) ∉
      circleSet (bandCurve G (τ, 0)) ∪ circleSet (upperCircle L H) := by
    rw [hbe]
    exact hother s u hu.le hqN (hsin s hhalf)
  obtain ⟨sy, sy', hsy, hsy', hjump⟩ := hcedge
  have hav : ∀ (e : Fin (L.genus + H.genus) → ℝ) z,
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (e k))) = z →
      (z = y ∨ z = y') → Circle.exp (e (arcPlace L H l)) ∉ A := fun e z hz hzy hmem => by
    refine disjoint_left.1 hAd (mem_image_of_mem _ hmem) ?_
    have h := hz ▸ SymmetricProductSpace.mem_points_mk.2 ⟨arcPlace L H l, rfl⟩
    rcases hzy with rfl | rfl
    exacts [.inl h, .inr h]
  have hcount := crossCount_eq_of_mem hAp (hav sy y hsy (.inl rfl)) (hav sy' y' hsy' (.inr rfl))
    ha hb
  have hsub : C ⊆ circleSet c ∪
      (circleSet (bandCurve G (τ, 0)) ∪ circleSet (upperCircle L H)) :=
    fun z hz => hz.elim (fun h => h.imp_right Or.inl) fun h => Or.inr (Or.inr h)
  have hlocα : ∀ᶠ z in 𝓝 (c (arcPlace L H l) (Circle.exp α)), z ∈ C →
      z ∈ range (c (arcPlace L H l)) := by
    have hothers : IsClosed (⋃ k, ⋃ _ : k ≠ arcPlace L H l, range (c k)) :=
      isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ =>
        (isCompact_range (hc.continuous k)).isClosed
    filter_upwards [(((hcl hMf).union hup).union hothers).isOpen_compl.mem_nhds
      (show c (arcPlace L H l) (Circle.exp α) ∈ _ from fun h => h.elim hαC' fun h => by
        obtain ⟨k, hk, hm⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hc.disjoint hk) hm (mem_range_self _))] with z hz hzC
    rcases hsub hzC with h | h
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      by_cases hkl : k = arcPlace L H l
      · exact hkl ▸ hk
      · exact absurd (.inr (mem_iUnion₂.2 ⟨k, hkl, hk⟩)) hz
    · exact absurd (.inl h) hz
  have hjump0 : crossCount β (sy (arcPlace L H l)) (sy' (arcPlace L H l)) = 0 := by
    rw [← hcount]
    obtain ⟨m, hm, hev'⟩ := exists_eventually_hasJump (hc.injective _) (hc.contMDiff _)
      (hc.velocity_ne_zero _) (θ := α) (mem_chart_source ℂ _) (f := f)
      (hlocα.mono fun z hz hzc => HS.eventually_eq_of_components hC hconst fun h => hzc (hz h))
    refine ((hjump _ α hαC').unique hev'.self_of_nhds.1).trans (hm ?_)
    have h' : ∀ᶠ z in 𝓝 (c (arcPlace L H l) (Circle.exp α)), z ∉ C → f z = 0 := by
      rw [hae.trans ht₁eq]; exact hzero₁
    filter_upwards [h', hlocα] with z hz hz' hzr
    exact hz fun h => hzr (hz' h)
  obtain ⟨-, v₀, hv₀⟩ := HS.exists_eventually_eq_of_hasJump_zero hC hconst hc
    ((hcl hMf).union hup) (fun z hz => .inl (.inl hz)) hsub hβC' (hjump0 ▸ hjump _ β hβC')
  rw [hbe] at hv₀
  -- the point itself
  have hne0 : u ≠ 0 := by
    rintro rfl
    exact hqC (.inl (.inl (mem_iUnion.2 ⟨arcPlace L H l, _, hbe⟩)))
  have hnew : u ≠ τ * Real.sin s := by
    rintro rfl
    exact hqC (.inl (.inr (mem_iUnion.2 ⟨arcPlace L H l, Circle.exp s, hMt s⟩)))
  rcases lt_or_ge (max 0 (τ * Real.sin s)) u with h | h
  · exact hbeyond _ s u u hu.le hu.le hqN (.inl h)
  rcases lt_or_ge u (min 0 (τ * Real.sin s)) with h' | h'
  · exact hbeyond _ s u u hu.le hu.le hqN (.inr h')
  obtain ⟨e, he0, hev'⟩ := Metric.eventually_nhds_iff.1
    ((hcu s).continuousAt.eventually hv₀)
  have hws := abs_le.1 (hw s)
  rcases lt_or_gt_of_ne (hsin s hhalf) with hneg | hpos'
  · rw [max_eq_left hneg.le] at h
    rw [min_eq_right hneg.le] at h'
    have hu0 := lt_of_le_of_ne h hne0
    have huw := lt_of_le_of_ne h' hnew.symm
    obtain ⟨d, hd, hde, hdw, hdr⟩ : ∃ d > 0, d < e ∧ d < -(τ * Real.sin s) ∧ d ≤ r :=
      ⟨min (min (e / 2) (-(τ * Real.sin s) / 2)) r, lt_min (lt_min (half_pos he0) (by linarith)) hr,
        by linarith [(min_le_left (min (e / 2) (-(τ * Real.sin s) / 2)) r).trans (min_le_left _ _)],
        by linarith
          [(min_le_left (min (e / 2) (-(τ * Real.sin s) / 2)) r).trans (min_le_right _ _)],
        min_le_right _ _⟩
    have hdr' : |d| ≤ r := by rwa [abs_of_pos hd]
    have hoffd := hoff _ s u d hu.le hdr' hqN hd.ne' (by linarith)
    have hoffd' := hoff _ s u (-d) hu.le (by rwa [abs_neg]) hqN (by linarith) (by linarith)
    have h1 := hev' (y := d) (by simpa [Real.dist_eq, abs_of_pos hd] using hde) hoffd
    have h2 := hev' (y := -d) (by simpa [Real.dist_eq, abs_of_pos hd] using hde) hoffd'
    have h3 := hbeyond _ s u d hu.le hdr' hqN (.inl (max_lt hd (by linarith)))
    rw [hseg s u (-d) (fun z hz => ?_) u hu.le hqN, h2, ← h1, h3]
    have hlo : τ * Real.sin s < z := (lt_min huw (by linarith)).trans_le hz.1
    have hhi : z < 0 := hz.2.trans_lt (max_lt hu0 (by linarith))
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, hhi.ne, hlo.ne'⟩
  · rw [max_eq_right hpos'.le] at h
    rw [min_eq_left hpos'.le] at h'
    have hu0 := lt_of_le_of_ne h' hne0.symm
    have huw := lt_of_le_of_ne h hnew
    obtain ⟨d, hd, hde, hdw, hdr⟩ : ∃ d > 0, d < e ∧ d < τ * Real.sin s ∧ d ≤ r :=
      ⟨min (min (e / 2) (τ * Real.sin s / 2)) r, by positivity,
        by linarith [(min_le_left (min (e / 2) (τ * Real.sin s / 2)) r).trans (min_le_left _ _)],
        by linarith [(min_le_left (min (e / 2) (τ * Real.sin s / 2)) r).trans (min_le_right _ _)],
        min_le_right _ _⟩
    have hdr' : |d| ≤ r := by rwa [abs_of_pos hd]
    have hoffd := hoff _ s u d hu.le hdr' hqN hd.ne' (by linarith)
    have hoffd' := hoff _ s u (-d) hu.le (by rwa [abs_neg]) hqN (by linarith) (by linarith)
    have h1 := hev' (y := d) (by simpa [Real.dist_eq, abs_of_pos hd] using hde) hoffd
    have h2 := hev' (y := -d) (by simpa [Real.dist_eq, abs_of_pos hd] using hde) hoffd'
    have h3 := hbeyond _ s u (-d) hu.le (by rwa [abs_neg]) hqN
      (.inr (lt_min (by linarith) (by linarith)))
    rw [hseg s u d (fun z hz => ?_) u hu.le hqN, h1, ← h2, h3]
    have hlo : 0 < z := (lt_min hu0 (by linarith)).trans_le hz.1
    have hhi : z < τ * Real.sin s := hz.2.trans_lt (max_lt huw (by linarith))
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, hlo.ne', hhi.ne⟩

end FloerTheory.BorderedUniqueness.Lower

end
