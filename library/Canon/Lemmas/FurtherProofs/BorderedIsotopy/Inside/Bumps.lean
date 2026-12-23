/-
Perturbations of the structures supported at injective points of a curve inside.
-/
import Canon.Lemmas.BorderedFloer.Strips.Transversality.Bumps
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Inside.Basic

/-!
# Perturbations at injective points of a curve inside

Near an injective point with a value outside `C` only nearby points of the curve are sent near its
pair of a first coordinate and a surface value.  So the cut off directions of perturbation change
the equation of the curve only near the point, and they can prescribe the change there.

## Main results

* `BorderedFloer.Isotopy.IsInsideCurve.exists_nhds_preimage_subset`: only nearby points.
* `BorderedFloer.Isotopy.IsInsideCurve.exists_bump_fields`: bumps of every field at the point.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis BorderedFloer.Strips

noncomputable section

namespace BorderedFloer.Isotopy.IsInsideCurve

/-- Near an injective point with a value outside `C` only nearby points of the curve are sent near
its pair of a first coordinate and a surface value. -/
theorem exists_nhds_preimage_subset {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S] {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] [CompactSpace X]
    {J : ℝ → ∀ a : S, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a} {Pm Pp : Set X}
    {C : Set S} {u : X → S} {v : X → ℂ} (h : IsInsideCurve J Pm Pp C u v) {q : X} (hqC : u q ∉ C)
    (hinj : ∀ p ∉ Pm ∪ Pp, u p = u q → (v p).re = (v q).re → p = q) {M : Set X}
    (hM : M ∈ 𝓝 q) :
    ∃ O ∈ 𝓝 ((v q).re, u q), ∀ p ∉ Pm ∪ Pp, ((v p).re, u p) ∈ O → p ∈ M := by
  have hloc : ∀ p ∈ (interior M)ᶜ, ∃ N ∈ 𝓝 p, ∃ O ∈ 𝓝 ((v q).re, u q),
      ∀ p' ∈ N, p' ∉ Pm ∪ Pp → ((v p').re, u p') ∉ O := by
    intro p hp
    by_cases hup : u p = u q
    · have hP : p ∉ Pm ∪ Pp := fun hP =>
        hqC (hup ▸ h.mem_of_boundary p (h.isStripMap.subset_boundary hP))
      have hre : (v p).re ≠ (v q).re := fun he =>
        hp (hinj p hP hup he ▸ mem_interior_iff_mem_nhds.2 hM)
      obtain ⟨A₁, A₂, h1, h2, m1, m2, hd⟩ := t2_separation hre
      have hc : ContinuousAt (fun p => (v p).re) p := Complex.continuous_re.continuousAt.comp
        (h.isStripMap.continuousOn.continuousAt
          (h.isStripMap.finite.isClosed.isOpen_compl.mem_nhds hP))
      exact ⟨_, hc.preimage_mem_nhds (h1.mem_nhds m1), A₂ ×ˢ univ,
        prod_mem_nhds (h2.mem_nhds m2) univ_mem,
        fun p' hp' _ hO => disjoint_left.1 hd hp' hO.1⟩
    · obtain ⟨A₁, A₂, h1, h2, m1, m2, hd⟩ := t2_separation hup
      exact ⟨_, h.continuous.continuousAt.preimage_mem_nhds (h1.mem_nhds m1), univ ×ˢ A₂,
        prod_mem_nhds univ_mem (h2.mem_nhds m2),
        fun p' hp' _ hO => disjoint_left.1 hd hp' hO.2⟩
  choose! N hN O hO hNO using hloc
  obtain ⟨t, htM, ht⟩ := isOpen_interior.isClosed_compl.isCompact.elim_nhds_subcover N hN
  refine ⟨⋂ p ∈ t, O p, (biInter_finset_mem t).2 fun p hp => hO p (htM p hp),
    fun p hp hpO => by_contra fun hpM => ?_⟩
  obtain ⟨p₀, hp₀, hpN⟩ := mem_iUnion₂.1 (ht fun hh => hpM (interior_subset hh))
  exact hNO p₀ (htM p₀ hp₀) p hpN hp (mem_iInter₂.1 hpO p₀ hp₀)

/-- **Bumps of every field.** In a coordinate `π` about a point `q` near which only nearby points
have nearby pairs, and at which the derivative `G` of the surface value in the chart at it is not
zero, every vector is the value at the centre of a continuous field `w` such that, as near as
wished, some direction of perturbation changes the equation in this coordinate by a non-negative
bump times `w` and changes it at no other point of the curve. -/
theorem exists_bump_fields {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
    {V C : Set H.Surface} {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X]
    [CompactSpace X] {Pm Pp : Set X} {u : X → H.Surface} {v : X → ℂ}
    (h : IsInsideCurve (S := H.Surface) J Pm Pp C u v) (hJ : J ∈ H.structuresSplitOver V) {q : X}
    (hqC : u q ∉ C) (hqV : u q ∉ closure V)
    (hinj : ∀ p ∉ Pm ∪ Pp, u p = u q → (v p).re = (v q).re → p = q)
    {Ω₀ : Set ℂ} (hΩ₀ : IsOpen Ω₀) {π : ℂ → X} {z₀ : ℂ} (hz₀ : z₀ ∈ Ω₀) (hq : π z₀ = q)
    (hπc : ContinuousOn π Ω₀) (hπi : InjOn π Ω₀) (hπP : ∀ z ∈ Ω₀, π z ∉ Pm ∪ Pp)
    (hmap : map π (𝓝 z₀) = 𝓝 q) (hre : (v q).re ∈ Ioo (0 : ℝ) 1) {G : ℂ → ℂ}
    (hG : ContinuousOn G Ω₀) (hG₀ : G z₀ ≠ 0) (v₀ : ℂ) :
    ∃ w : ℂ → ℂ, ContinuousAt w z₀ ∧ w z₀ = v₀ ∧ ∀ W ∈ 𝓝 z₀,
      ∃ (Y : DirectionOf H V) (β : ℂ → ℝ), (∀ z, 0 ≤ β z) ∧ β z₀ = 1 ∧
        Continuous (fun z => β z • w z) ∧ HasCompactSupport (fun z => β z • w z) ∧
        tsupport (fun z => β z • w z) ⊆ W ∧
        (∀ p ∉ Pm ∪ Pp, p ∉ π '' W → Y.1 (v p).re (u p) = 0) ∧
        ∀ z ∈ Ω₀, u (π z) ∈ (chartAt ℂ (u q)).source → (v (π z)).re ∈ Icc (0 : ℝ) 1 →
          β z • w z = (coefficients Y.1 (u q) ((v (π z)).re, extChartAt 𝓘(ℝ, ℂ) (u q) (u (π z))))
              (coefficients J (u q) ((v (π z)).re, extChartAt 𝓘(ℝ, ℂ) (u q) (u (π z))) (G z)) -
            (coefficients J (u q) ((v (π z)).re, extChartAt 𝓘(ℝ, ℂ) (u q) (u (π z))))
              (coefficients Y.1 (u q) ((v (π z)).re,
                extChartAt 𝓘(ℝ, ℂ) (u q) (u (π z))) (G z)) := by
  set a := u q
  set φ := extChartAt 𝓘(ℝ, ℂ) a
  obtain ⟨hsq, hsm⟩ := isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJ.1
  set P : ℂ → ℝ × ℂ := fun z => ((v (π z)).re, φ (u (π z)))
  set j : ℂ → ℂ →L[ℝ] ℂ := fun z => coefficients J a (P z)
  have hva : ∀ z ∈ Ω₀, ContinuousAt (fun z => v (π z)) z := fun z hz =>
    (h.isStripMap.continuousOn.continuousAt (h.isStripMap.finite.isClosed.isOpen_compl.mem_nhds
      (hπP z hz))).comp (hπc.continuousAt (hΩ₀.mem_nhds hz))
  have hua : ∀ z ∈ Ω₀, ContinuousAt (fun z => u (π z)) z := fun z hz =>
    h.continuous.continuousAt.comp (hπc.continuousAt (hΩ₀.mem_nhds hz))
  -- a domain on which the coordinates stay in the chart
  set Ω₁ : Set ℂ := {z ∈ Ω₀ | u (π z) ∈ (chartAt ℂ a).source ∧ (v (π z)).re ∈ Ioo (0 : ℝ) 1}
  have hΩ₁o : IsOpen Ω₁ := by
    refine isOpen_iff_mem_nhds.2 fun z ⟨hz, h1, h2⟩ => inter_mem (hΩ₀.mem_nhds hz) (inter_mem
      ((hua z hz).preimage_mem_nhds ((chartAt ℂ a).open_source.mem_nhds h1))
      ((Complex.continuous_re.continuousAt.comp (hva z hz)).preimage_mem_nhds
        (isOpen_Ioo.mem_nhds h2)))
  have hz₁ : z₀ ∈ Ω₁ := ⟨hz₀, by rw [hq]; exact mem_chart_source ℂ a, by rw [hq]; exact hre⟩
  have hPmem : ∀ z ∈ Ω₁, P z ∈ PathSpace.chartDomain ℂ a := fun z hz =>
    ⟨Ioo_subset_Icc_self hz.2.2, φ.map_source (by rw [extChartAt_source]; exact hz.2.1)⟩
  have hPc : ∀ z ∈ Ω₁, ContinuousAt P z := fun z hz =>
    (Complex.continuous_re.continuousAt.comp (hva z hz.1)).prodMk
      (ContinuousAt.comp (g := φ) (continuousAt_extChartAt' (by
        rw [extChartAt_source]; exact hz.2.1)) (hua z hz.1))
  have hjc : ContinuousOn j Ω₁ := (hsm a).continuousOn.comp
    (fun z hz => (hPc z hz).continuousWithinAt) hPmem
  have hjsq : ∀ b, j z₀ (j z₀ b) = -b := fun b => by
    have hj : j z₀ = J (v q).re a := by
      show coefficients J a ((v (π z₀)).re, φ (u (π z₀))) = _
      rw [hq]
      exact coefficients_self J (v q).re a
    rw [hj]
    exact hsq _ (Ioo_subset_Icc_self hre) a b
  obtain ⟨L, hL⟩ := exists_commutator_eq hjsq hG₀ v₀
  set w : ℂ → ℂ := fun z => L (j z (G z)) - j z (L (G z))
  have hwc : ContinuousOn w Ω₁ := (L.continuous.comp_continuousOn
    (hjc.clm_apply (hG.mono fun z hz => hz.1))).sub
      (hjc.clm_apply (L.continuous.comp_continuousOn (hG.mono fun z hz => hz.1)))
  refine ⟨w, hwc.continuousAt (hΩ₁o.mem_nhds hz₁), hL, fun W hW => ?_⟩
  obtain ⟨δ, hδ, hδs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hW (hΩ₁o.mem_nhds hz₁))
  have hM : π '' Metric.closedBall z₀ δ ∈ 𝓝 q := by
    rw [← hmap]
    exact image_mem_map (Metric.closedBall_mem_nhds z₀ hδ)
  obtain ⟨O, hO, hOM⟩ := h.exists_nhds_preimage_subset hqC hinj hM
  obtain ⟨χ, Y, hχ, hχ0, hχ1, -, hcoef, hoff, hYoff⟩ := exists_bump_direction (v q).re hqV hO L
  set β : ℂ → ℝ := Ω₁.indicator fun z => χ (P z)
  have hβsupp : Function.support β ⊆ Metric.closedBall z₀ δ := fun z hz => by
    have hz1 : z ∈ Ω₁ := mem_of_indicator_ne_zero hz
    have hne : χ (P z) ≠ 0 := fun h0 => hz (by simp [β, indicator_of_mem hz1, h0])
    by_contra hzb
    refine hne (hoff _ fun hP => hzb ?_)
    have hP' : ((v (π z)).re, u (π z)) ∈ O := by
      have hl := φ.left_inv (show u (π z) ∈ φ.source by rw [extChartAt_source]; exact hz1.2.1)
      simp only [P] at hP; rwa [hl] at hP
    obtain ⟨z', hz', he⟩ := hOM _ (hπP z hz1.1) hP'
    rwa [hπi (hδs hz').2.1 hz1.1 he] at hz'
  have hts : tsupport (fun z => β z • w z) ⊆ Metric.closedBall z₀ δ :=
    closure_minimal (fun z hz => hβsupp (fun h0 => hz (by simp [h0]))) Metric.isClosed_closedBall
  refine ⟨Y, β, fun z => indicator_nonneg (fun y _ => hχ0 _) z, ?_, ?_,
    (isCompact_closedBall z₀ δ).of_isClosed_subset (isClosed_tsupport _) hts,
    hts.trans fun z hz => (hδs hz).1, fun p hp hpW => hYoff _ _ fun hP => hpW
      (image_mono (fun z hz => (hδs hz).1) (hOM p hp hP)), fun z hz hzc hzr => ?_⟩
  · simp only [β, indicator_of_mem hz₁, P, hq]
    exact hχ1
  · refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ Ω₁
    · refine ContinuousAt.congr (f := fun y => χ (P y) • w y) ?_ ?_
      · exact (hχ.continuous.continuousAt.comp (hPc z hz)).smul
          (hwc.continuousAt (hΩ₁o.mem_nhds hz))
      · filter_upwards [hΩ₁o.mem_nhds hz] with y hy
        simp [β, indicator_of_mem hy]
    · refine continuousAt_const.congr (f := fun _ => (0 : ℂ)) ?_
      filter_upwards [(isClosed_tsupport (fun z => β z • w z)).isOpen_compl.mem_nhds
        fun h' => hz (hδs (hts h')).2] with y hy
      exact (image_eq_zero_of_notMem_tsupport (f := fun z => β z • w z) hy).symm
  · have hmem : P z ∈ PathSpace.chartDomain ℂ a :=
      ⟨hzr, φ.map_source (by rw [extChartAt_source]; exact hzc)⟩
    rw [hcoef _ hmem]
    have hβ : β z = χ (P z) := by
      by_cases hz1 : z ∈ Ω₁
      · simp [β, indicator_of_mem hz1]
      · refine (indicator_of_notMem hz1 _).trans (hoff _ fun hP => hz1 ?_).symm
        have hP' : ((v (π z)).re, u (π z)) ∈ O := by
          have hl := φ.left_inv (show u (π z) ∈ φ.source by rw [extChartAt_source]; exact hzc)
          simp only [P] at hP; rwa [hl] at hP
        obtain ⟨z', hz', he⟩ := hOM _ (hπP z hz) hP'
        exact hπi (hδs hz').2.1 hz he ▸ (hδs hz').2
    show β z • (L (j z (G z)) - j z (L (G z))) = _
    rw [hβ]
    simp only [j, P, smul_apply, map_smul, smul_sub]

end BorderedFloer.Isotopy.IsInsideCurve
