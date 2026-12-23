/-
The coordinate of the end of a parametrisation of the hyperboloid plane.
-/
import Canon.FloerApplications.TaubesIsomorphism.Orientation
import Canon.Lemmas.FloerApplications.Taubes.PlaneChart
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The end of the plane

At its puncture a parametrisation of a translate of the plane is the sphere at infinity: in the
chart there, the point with coordinate `w` is a holomorphic function of `1 / w` with a simple
zero.  So the coordinate of the end is the logarithm of `‖w‖`, up to a constant and a term that
decays like `1 / ‖w‖`.

## Main results

* `FarFloer.Taubes.HyperboloidPlane.exists_planeChart_of_parametrises`: one puncture, one chart.
* `FarFloer.Taubes.HyperboloidPlane.exists_endCoordinate_bound`: the coordinate of the end.
-/

open scoped Manifold ContDiff Topology
open Set Filter EmbeddedContact EmbeddedContact.Hyperboloid
open Manifold3.RadialForm (Space3)

noncomputable section

namespace FarFloer.Taubes.HyperboloidPlane

/-- A parametrisation of a translate of the plane has one puncture and a coordinate. -/
theorem exists_planeChart_of_parametrises {c : ℝ}
    {u : ↥(translate c planeCurrent).support → Parametrisation Space3}
    (hu : Parametrises form adaptedStructure (Finsupp.single (range circle) 1) 0
      (translate c planeCurrent) u) (k : ↥(translate c planeCurrent).support) :
    Nonempty (PlaneChart (u k)) ∧ ∃ p, (u k).punctures = {p} ∧
      (u k).IsEnd form p 1 (range circle) 1 := by
  classical
  obtain ⟨hcur, him, P, N, hends, hP, hN⟩ := hu
  set S := (fun q : ℝ × Space3 => (q.1 + c, q.2)) '' range planeFun
  have h𝒞 : translate c planeCurrent = Finsupp.single S 1 := by
    rw [planeCurrent, translate, Finsupp.mapDomain_single]
  have hmem : ∀ j : ↥(translate c planeCurrent).support, (j : Set (ℝ × Space3)) = S := fun j => by
    have hj : (j : Set (ℝ × Space3)) ∈ (Finsupp.single S 1).support := by rw [← h𝒞]; exact j.2
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset hj)
  have hone : translate c planeCurrent (k : Set (ℝ × Space3)) = 1 := by
    rw [hmem k]
    exact (congrArg (fun f : Set (ℝ × Space3) →₀ ℕ => f S) h𝒞).trans Finsupp.single_eq_same
  have huniv : (Finset.univ : Finset ↥(translate c planeCurrent).support) = {k} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun j _ =>
      Subtype.ext ((hmem j).trans (hmem k).symm)⟩
  rw [huniv, Finset.sum_singleton, hone, one_smul] at hP hN
  have hpos := forall_positive_end (hends k) hN.symm
  refine ⟨nonempty_planeChart (hcur k) (a := c) ((him k).trans (hmem k)) hpos, ?_⟩
  obtain ⟨σ, C, m, hend, hPk, -⟩ := hends k
  have hσ : ∀ z ∈ (u k).punctures, σ z = 1 := fun z hz => by
    obtain ⟨C', m', he⟩ := hpos z hz
    exact (hend z hz).sign_unique he
  have hC : ∀ z ∈ (u k).punctures, C z = range circle := fun z hz =>
    eq_circle_of_isEnd (hend z hz)
  have hsum : ∑ z ∈ (u k).punctures, m z = 1 := by
    have h := congrArg (fun f : Set Space3 →₀ ℕ => f (range circle)) (hP.trans hPk)
    simp only [Finsupp.single_eq_same, Finsupp.finsetSum_apply, Finset.filter_true_of_mem hσ] at h
    rw [h]
    exact Finset.sum_congr rfl fun z hz => by rw [hC z hz, Finsupp.single_eq_same]
  have hcard : (u k).punctures.card ≤ 1 := by
    refine le_of_le_of_eq ?_ hsum
    simpa using Finset.card_nsmul_le_sum _ m 1 fun z hz => (hend z hz).1
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (le_antisymm hcard (Finset.card_pos.2
    (Finset.nonempty_of_sum_ne_zero (hsum.trans_ne one_ne_zero))))
  have hmp : m p = 1 := by simpa [hp] using hsum
  have hpmem : p ∈ (u k).punctures := hp ▸ Finset.mem_singleton_self p
  refine ⟨p, hp, ?_⟩
  rw [← hC p hpmem, ← hmp, ← hσ p hpmem]
  exact hend p hpmem

variable {v : Parametrisation Space3} {p : v.Domain}

theorem interior_eq_compl (hp : v.punctures = {p}) : v.interior = {p}ᶜ := by
  rw [Parametrisation.interior, hp, Finset.coe_singleton]

variable [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] (P : PlaneChart v)

omit [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
/-- The coordinate is holomorphic. -/
theorem mdifferentiableOn_coord : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) P.coord v.interior := fun z hz => by
  obtain ⟨c, H⟩ := P.isPlaneCoordinate z hz
  obtain ⟨hc, hd⟩ := H.hasMFDerivAt
  refine MDifferentiableAt.mdifferentiableWithinAt ?_
  rw [mdifferentiableAt_iff]
  refine ⟨hc, ?_⟩
  simp only [mfld_simps, chartAt_self_eq] at hd ⊢
  exact (hasFDerivAt_of_restrictScalars (f' := c • ContinuousLinearMap.id ℂ ℂ) ℝ
    (hasFDerivWithinAt_univ.1 hd) (by ext; simp)).differentiableAt.differentiableWithinAt

omit [CompactSpace v.Domain] in
/-- The point with a coordinate is a holomorphic function of it. -/
theorem mdifferentiable_point : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) P.point := by
  have : IsManifold 𝓘(ℂ) 1 v.Domain := IsManifold.of_le (n := ω) le_top
  refine fun w => (RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn
    EmbeddedContact.Hyperboloid.isOpen_interior isOpen_univ (mdifferentiableOn_coord P)
    ⟨mapsTo_univ _ _, fun z hz z' hz' e => ?_, fun w _ => ⟨_, P.point_mem w, P.coord_point w⟩⟩
    ⟨P.point_coord, fun w _ => P.coord_point w⟩ P.contMDiff_point.continuous.continuousOn
    w (mem_univ w)).mdifferentiableAt univ_mem
  rw [← P.point_coord z hz, e, P.point_coord z' hz']

omit [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
/-- The coordinate is holomorphic at infinity. -/
theorem tendsto_point (hp : v.punctures = {p}) :
    Tendsto P.point (cocompact ℂ) (𝓝 p) := by
  refine tendsto_nhds.2 fun W hW hpW => mem_cocompact.2
    ⟨P.point ⁻¹' Wᶜ, P.isCompact_preimage _ hW.isClosed_compl.isCompact ?_, ?_⟩
  · rw [interior_eq_compl hp]
    exact fun z hz e => hz (mem_singleton_iff.1 e ▸ hpW)
  · rw [preimage_compl, compl_compl]

omit [CompactSpace v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
/-- Near the puncture the coordinate is large. -/
theorem tendsto_coord (hp : v.punctures = {p}) :
    Tendsto P.coord (𝓝[≠] p) (cocompact ℂ) := by
  refine hasBasis_cocompact.tendsto_right_iff.2 fun K hK => ?_
  have hp' : p ∉ P.point '' K := by
    rintro ⟨w, -, e⟩
    have := P.point_mem w
    rw [interior_eq_compl hp] at this
    exact this e
  filter_upwards [nhdsWithin_le_nhds
      ((hK.image P.contMDiff_point.continuous).isClosed.isOpen_compl.mem_nhds hp'),
    self_mem_nhdsWithin] with z hz hzp hzK
  exact hz ⟨_, hzK, P.point_coord z ((interior_eq_compl hp).symm ▸ hzp)⟩

/-- **The puncture is infinity**: in the chart there the point with coordinate `w` is a
holomorphic function of `1 / w` with a simple zero. -/
theorem exists_endFunction (hp : v.punctures = {p}) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G 0 = 0 ∧ deriv G 0 ≠ 0 ∧
      ∀ᶠ ξ in 𝓝 0, ξ ≠ 0 → P.point ξ⁻¹ ∈ (chartAt ℂ p).source ∧
        chartAt ℂ p (P.point ξ⁻¹) - chartAt ℂ p p = G ξ := by
  have : IsManifold 𝓘(ℂ) 1 v.Domain := IsManifold.of_le (n := ω) le_top
  set φ := chartAt ℂ p
  have hps : p ∈ φ.source := mem_chart_source ℂ p
  have hpt : φ p ∈ φ.target := φ.map_source hps
  have hint : ∀ w, P.point w ≠ p := fun w e => by
    have := P.point_mem w
    rw [interior_eq_compl hp] at this
    exact this e
  -- the point as a function of `1 / w`
  have hinv : Tendsto (fun ξ : ℂ => P.point ξ⁻¹) (𝓝[≠] 0) (𝓝 p) :=
    (tendsto_point P hp).comp (Metric.cobounded_eq_cocompact (α := ℂ) ▸ tendsto_inv₀_nhdsNE_zero)
  have hsrc : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), P.point ξ⁻¹ ∈ φ.source :=
    hinv.eventually_mem (φ.open_source.mem_nhds hps)
  set g : ℂ → ℂ := fun ξ => φ (P.point ξ⁻¹) - φ p
  have hg : AnalyticAt ℂ (Function.update g 0 0) 0 := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · filter_upwards [hsrc, self_mem_nhdsWithin] with ξ hξ (hξ0 : ξ ≠ 0)
      refine DifferentiableAt.congr_of_eventuallyEq ?_ ((eventually_ne_nhds hξ0).mono
        fun x hx => Function.update_of_ne hx _ _)
      exact ((mdifferentiableAt_iff_differentiableAt.1 ((mdifferentiableAt_atlas (I := 𝓘(ℂ))
        (chart_mem_atlas ℂ p) hξ).comp _ (mdifferentiable_point P ξ⁻¹))).comp ξ
          (differentiableAt_inv hξ0)).sub_const _
    · rw [continuousAt_update_same]
      simpa [g] using ((φ.continuousAt hps).tendsto.comp hinv).sub_const (φ p)
  -- its inverse
  set k : ℂ → ℂ := fun η => (P.coord (φ.symm (φ p + η)))⁻¹
  have htgt : ∀ᶠ η in 𝓝 (0 : ℂ), φ p + η ∈ φ.target :=
    (continuous_const.add continuous_id).continuousAt.eventually_mem
      (φ.open_target.mem_nhds (by simpa using hpt))
  have hback : Tendsto (fun η => φ.symm (φ p + η)) (𝓝[≠] 0) (𝓝[≠] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto (fun η : ℂ => φ p + η) (𝓝 0) (𝓝 (φ p)) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).const_add (φ p)
      have := ((φ.continuousAt_symm hpt).tendsto.comp h1)
      rw [φ.left_inv hps] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds htgt, self_mem_nhdsWithin] with η hη (hη0 : η ≠ 0) e
      have e' : φ (φ.symm (φ p + η)) = φ p := congrArg φ e
      rw [φ.right_inv hη] at e'
      simp [hη0] at e'
  have hk : AnalyticAt ℂ (Function.update k 0 0) 0 := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds htgt, hback.eventually self_mem_nhdsWithin,
        hback.eventually ((tendsto_coord P hp).eventually
          (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact),
        self_mem_nhdsWithin] with η hη hne hne0 (hη0 : η ≠ 0)
      refine DifferentiableAt.congr_of_eventuallyEq ?_ ((eventually_ne_nhds hη0).mono
        fun x hx => Function.update_of_ne hx _ _)
      refine DifferentiableAt.inv ?_ hne0
      refine (mdifferentiableAt_iff_differentiableAt.1
        (((mdifferentiableOn_coord P).mdifferentiableAt
          (EmbeddedContact.Hyperboloid.isOpen_interior.mem_nhds
            ((interior_eq_compl hp).symm ▸ hne))).comp _
          (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (chart_mem_atlas ℂ p) hη))).comp η ?_
      exact differentiableAt_id.const_add _
    · rw [continuousAt_update_same]
      exact tendsto_inv₀_cobounded.comp
        (Metric.cobounded_eq_cocompact (α := ℂ) ▸ (tendsto_coord P hp).comp hback)
  have hev : ∀ᶠ ξ in 𝓝 (0 : ℂ), ξ ≠ 0 → P.point ξ⁻¹ ∈ φ.source :=
    eventually_nhdsWithin_iff.1 hsrc
  refine ⟨_, hg, Function.update_self .., ?_, hev.mono fun ξ hξ hξ0 =>
    ⟨hξ hξ0, (Function.update_of_ne hξ0 0 g).symm⟩⟩
  intro h0
  have hid : (fun ξ => Function.update k 0 0 (Function.update g 0 0 ξ)) =ᶠ[𝓝 0] id := by
    filter_upwards [hev] with ξ hξ
    rcases eq_or_ne ξ 0 with rfl | hξ0
    · simp
    · have hne : g ξ ≠ 0 := fun e => hint _ (φ.injOn (hξ hξ0) hps (sub_eq_zero.1 e))
      rw [Function.update_of_ne hξ0, Function.update_of_ne hne]
      simp [k, g, φ.left_inv (hξ hξ0), P.coord_point]
  have hd := HasDerivAt.comp (0 : ℂ)
    (show HasDerivAt (Function.update k 0 0) (deriv (Function.update k 0 0) 0)
      (Function.update g 0 0 0) by
        rw [Function.update_self]; exact hk.differentiableAt.hasDerivAt)
    hg.differentiableAt.hasDerivAt
  rw [h0, mul_zero] at hd
  exact zero_ne_one ((hd.congr_of_eventuallyEq hid.symm).unique (hasDerivAt_id 0))

/-- **The end coordinate is the logarithm of the coordinate up to a decaying term.** -/
theorem exists_endCoordinate_bound (hp : v.punctures = {p}) :
    ∃ b C R : ℝ, 0 < R ∧ ∀ w : ℂ, R ≤ ‖w‖ → P.point w ∈ (chartAt ℂ p).source ∧
      |(endCoordinate v p 1 (P.point w)).re - (Real.log ‖w‖ / (2 * Real.pi) + b)| ≤ C / ‖w‖ := by
  obtain ⟨G, hG, hG0, hG1, hev⟩ := exists_endFunction P hp
  obtain ⟨s, hs, hsG⟩ := eventually_iff_exists_mem.1 hG.eventually_analyticAt
  have hH : DifferentiableAt ℂ (dslope G 0) 0 :=
    ((Complex.differentiableOn_dslope hs).2 fun x hx =>
      (hsG x hx).differentiableAt.differentiableWithinAt).differentiableAt hs
  have hH0 : dslope G 0 0 ≠ 0 := by rwa [dslope_same]
  set f : ℂ → ℝ := fun ξ => Real.log ‖dslope G 0 ξ‖
  have hf : DifferentiableAt ℝ f 0 :=
    ((hH.restrictScalars ℝ).norm ℝ hH0).log (norm_ne_zero_iff.2 hH0)
  obtain ⟨C, hC⟩ := hf.isBigO_sub.bound
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((hev.and hC).and (hH.continuousAt.eventually_ne hH0))
  refine ⟨-f 0 / (2 * Real.pi), C / (2 * Real.pi), 2 / δ, by positivity, fun w hw => ?_⟩
  have hw0 : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw
  have hξ : w⁻¹ ≠ 0 := inv_ne_zero (norm_pos_iff.1 hw0)
  obtain ⟨⟨hpt, hb⟩, hne⟩ := hball (show dist w⁻¹ 0 < δ by
    rw [dist_zero_right, norm_inv, inv_lt_iff_one_lt_mul₀ hw0]
    rw [div_le_iff₀ hδ] at hw
    linarith)
  obtain ⟨hsrc, heq⟩ := hpt hξ
  rw [inv_inv] at hsrc heq
  refine ⟨hsrc, ?_⟩
  have hG' : G w⁻¹ = w⁻¹ * dslope G 0 w⁻¹ := by
    have := sub_smul_dslope G 0 w⁻¹
    rw [hG0, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hlog : (endCoordinate v p 1 (P.point w)).re =
      (Real.log ‖w‖ - f w⁻¹) / (2 * Real.pi) := by
    rw [endCoordinate, heq, hG', Units.val_one, Int.cast_one,
      show (-((1 : ℂ) / (2 * Real.pi))) = ((-(1 / (2 * Real.pi)) : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul, Complex.log_re, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hξ)
        (norm_ne_zero_iff.2 hne), norm_inv, Real.log_inv]
    ring
  rw [hlog, show (Real.log ‖w‖ - f w⁻¹) / (2 * Real.pi) -
      (Real.log ‖w‖ / (2 * Real.pi) + -f 0 / (2 * Real.pi)) =
      -((f w⁻¹ - f 0) / (2 * Real.pi)) by ring, abs_neg, abs_div,
    abs_of_pos Real.two_pi_pos, div_right_comm]
  refine div_le_div_of_nonneg_right (hb.trans_eq ?_) Real.two_pi_pos.le
  rw [sub_zero, norm_inv, div_eq_mul_inv]

omit [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
/-- Far out on the end the point of a circle is in the chart and has that end coordinate. -/
theorem exists_coord_endPoint (hp : v.punctures = {p}) :
    ∃ S₀ : ℝ, ∀ S t, S₀ ≤ S →
      v.endPoint p 1 (Real.exp (-(2 * Real.pi) * S), t) ∈ v.interior ∧
        v.endPoint p 1 (Real.exp (-(2 * Real.pi) * S), t) ∈ (chartAt ℂ p).source ∧
        (endCoordinate v p 1 (v.endPoint p 1 (Real.exp (-(2 * Real.pi) * S), t))).re = S := by
  set φ := chartAt ℂ p
  have hps : p ∈ φ.source := mem_chart_source ℂ p
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.1 (φ.open_target.mem_nhds (φ.map_source hps))
  refine ⟨-Real.log (δ / 2) / (2 * Real.pi), fun S t hS => ?_⟩
  set r := Real.exp (-(2 * Real.pi) * S)
  have hr : r < δ := by
    rw [div_le_iff₀ Real.two_pi_pos] at hS
    calc r ≤ δ / 2 := by
          rw [← Real.exp_log (half_pos hδ)]
          exact Real.exp_le_exp.2 (by linarith)
      _ < δ := half_lt_self hδ
  set d : ℂ := r * Complex.exp (-((1 : ℤˣ) : ℤ) * (2 * Real.pi * t : ℝ) * Complex.I) with hd
  have hdn : ‖d‖ = r := by
    rw [hd, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp]
    simp [r]
  have hdt : φ p + d ∈ φ.target := hball (by simp [dist_eq_norm, hdn, hr])
  have hz : φ (v.endPoint p 1 (r, t)) = φ p + d := φ.right_inv hdt
  refine ⟨?_, φ.map_target hdt, ?_⟩
  · rw [interior_eq_compl hp]
    intro e
    rw [mem_singleton_iff.1 e, left_eq_add] at hz
    rw [hz, norm_zero] at hdn
    exact (Real.exp_pos _).ne hdn
  · rw [endCoordinate, hz, add_sub_cancel_left, Units.val_one, Int.cast_one,
      show (-((1 : ℂ) / (2 * Real.pi))) = ((-(1 / (2 * Real.pi)) : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul, Complex.log_re, hdn, Real.log_exp]
    field_simp

end FarFloer.Taubes.HyperboloidPlane

end
