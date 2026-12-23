/-
Spanning surfaces restrict to surfaces in the exterior of thin tubes.
-/
import Canon.Lemmas.Checks.Knot.SpanningExterior
import Canon.Lemmas.Covering.EquivariantPush
import Canon.Lemmas.Knot.ExteriorSurface
import Canon.Lemmas.Knot.SurfaceLocal
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeDiscCharts
import Canon.Lemmas.Knot.TubeScale

/-!
# A spanning surface in the exterior of thin tubes

The part of a spanning surface outside a thin enough tube of the link is a surface in the exterior
whose boundary meets each meridian transversally in one point.

## Main result

* `Knot.Link.IsSpanningSurface.eventually_isExteriorSurface`
-/

open Filter Metric Set Topology
open scoped Manifold ContDiff

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n} {F : Set M}

/-- A function on `ℝ × ℂ` that vanishes on the core and has a non-zero derivative there changes
along small circles about the core where it vanishes. -/
theorem eventually_fderiv_mul_I_ne_zero {A : ℝ × ℂ → ℝ} {t₀ : ℝ} (hA : ContDiffAt ℝ ∞ A (t₀, 0))
    (h0 : ∀ᶠ t in 𝓝 t₀, A (t, 0) = 0) (hd : fderiv ℝ A (t₀, 0) ≠ 0) :
    ∀ᶠ q in 𝓝 (t₀, (0 : ℂ)), q.2 ≠ 0 → A q = 0 → fderiv ℝ A q (0, q.2 * Complex.I) ≠ 0 := by
  set D := fderiv ℝ A (t₀, 0) with hDdef
  have hs : HasStrictFDerivAt A D (t₀, 0) := hA.hasStrictFDerivAt (by simp)
  -- the derivative along the core vanishes
  have hcore : D (1, 0) = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => A (t, 0)) (D (1, 0)) t₀ :=
      hs.hasFDerivAt.comp_hasDerivAt t₀
        (HasDerivAt.prodMk (hasDerivAt_id t₀) (hasDerivAt_const t₀ _))
    exact h1.unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq h0)
  set a := D (0, 1) with ha
  set b := D (0, Complex.I) with hb
  have hDw (w : ℂ) : D (0, w) = a * w.re + b * w.im := by
    have h1 : ((0 : ℝ), w) = w.re • ((0 : ℝ), (1 : ℂ)) + w.im • ((0 : ℝ), Complex.I) := by
      refine Prod.ext (by simp) ?_
      simp [Complex.re_add_im]
    rw [h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm w.im]
  have hab : 0 < a ^ 2 + b ^ 2 := by
    refine lt_of_le_of_ne (by positivity) fun h1 => hd ?_
    have h2 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have h3 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    refine ContinuousLinearMap.ext fun v => ?_
    have h4 : v = v.1 • ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), v.2) := by simp
    rw [h4, map_add, map_smul, hcore, hDw, h2, h3]
    simp
  obtain ⟨ε, hε, hεab⟩ : ∃ ε > 0, 2 * ε ^ 2 < a ^ 2 + b ^ 2 :=
    ⟨√(a ^ 2 + b ^ 2) / 2, by positivity, by
      rw [div_pow, Real.sq_sqrt hab.le]
      linarith⟩
  have h1 : ∀ᶠ q in 𝓝 (t₀, (0 : ℂ)), ‖fderiv ℝ A q - D‖ < ε := by
    have h2 : ContinuousAt (fderiv ℝ A) (t₀, 0) :=
      (hA.fderiv_right (m := 0) (by norm_num)).continuousAt
    filter_upwards [h2 (Metric.ball_mem_nhds _ hε)] with q hq
    exact mem_ball_iff_norm.1 hq
  have h2 : ∀ᶠ q : ℝ × ℂ in 𝓝 (t₀, (0 : ℂ)), ‖A q - A (q.1, 0) - D (q - (q.1, 0))‖ ≤
      ε * ‖q - (q.1, 0)‖ := by
    have h3 : Tendsto (fun q : ℝ × ℂ => (q, (q.1, (0 : ℂ)))) (𝓝 (t₀, 0)) (𝓝 ((t₀, 0), (t₀, 0))) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    exact h3.eventually (hs.isLittleO.def hε)
  filter_upwards [h1, h2, continuousAt_fst.eventually h0] with q hq1 hq2 hq0 hw hq hI
  have h3 : q - (q.1, 0) = (0, q.2) := Prod.ext (sub_self _) (sub_zero _)
  have hn (w : ℂ) : ‖((0 : ℝ), w)‖ = ‖w‖ := by simp [Prod.norm_def]
  have hx : (D (0, q.2)) ^ 2 ≤ (ε * ‖q.2‖) ^ 2 := by
    rw [hq, hq0, h3, sub_zero, zero_sub, norm_neg, hn] at hq2
    exact sq_le_sq' (abs_le.1 hq2).1 (abs_le.1 hq2).2
  have hy : (D (0, q.2 * Complex.I)) ^ 2 ≤ (ε * ‖q.2‖) ^ 2 := by
    have h4 := (fderiv ℝ A q - D).le_opNorm_of_le (hn (q.2 * Complex.I)).le
    rw [sub_apply, hI, zero_sub, norm_neg, norm_mul, Complex.norm_I, mul_one] at h4
    have h5 := abs_le.1 (h4.trans (mul_le_mul_of_nonneg_right hq1.le (norm_nonneg _)))
    exact sq_le_sq' h5.1 h5.2
  have hw2 : 0 < ‖q.2‖ ^ 2 := by positivity
  have hre : ‖q.2‖ ^ 2 = q.2.re ^ 2 + q.2.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hDw, mul_pow] at hx hy
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at hy
  nlinarith

/-- Near the link a spanning surface crosses the tori and the meridians of a tube transversally. -/
theorem exists_eventually_chart (hF : L.IsSpanningSurface F) (T : Tube L) (i : Fin n) (t₀ : ℝ) :
    ∀ᶠ q : ℝ × ℂ in 𝓝 (t₀, 0), q.2 ≠ 0 → T i q ∈ F → ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M,
      T i q ∈ φ.source ∧ φ.source ⊆ range (T i) ∧
        (∀ p, T i p ∈ φ.source → (T i p ∈ F ↔ φ (T i p) 0 = 0) ∧
          φ (T i p) 1 = ‖p.2‖ ^ 2 - ‖q.2‖ ^ 2) ∧
        deriv (fun θ : ℝ => φ (T i (q.1, q.2 * Circle.exp θ)) 0) 0 ≠ 0 := by
  have := L.isManifold
  have hcar t : T i (t, 0) ∈ L.carrier := by
    rw [T.core]
    exact mem_iUnion.2 ⟨i, t, rfl⟩
  obtain ⟨φ, hφ, hp, h1, h2⟩ := hF.2.2.2 (T i (t₀, 0)) (hcar t₀)
  obtain ⟨g, hg⟩ := T.exists_disc
  let A : ℝ × ℂ → ℝ := fun q => φ (T i q) 0
  have hΘ {q} (hq : T i q ∈ φ.source) : ContDiffAt ℝ ∞ (fun q => φ (T i q)) q := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (contMDiffAt_of_mem_maximalAtlas hφ hq).comp q (T.contMDiff_self i q)
  have hA {q} (hq : T i q ∈ φ.source) : ContDiffAt ℝ ∞ A q :=
    (EuclideanSpace.proj (0 : Fin 3) : _ →L[ℝ] ℝ).contDiff.contDiffAt.comp q (hΘ hq)
  have hsrc : ∀ᶠ q in 𝓝 ((t₀, 0) : ℝ × ℂ), T i q ∈ φ.source :=
    (T.continuous i).continuousAt.eventually (φ.open_source.mem_nhds hp)
  have h0 : ∀ᶠ t in 𝓝 t₀, A (t, 0) = 0 := by
    filter_upwards [(Continuous.prodMk_left (0 : ℂ)).continuousAt.eventually hsrc] with t ht
    exact ((TopManifold.mem_iff_of_image_source_inter_eq φ h2 ht).1 (hcar t)).1
  have hd : fderiv ℝ A (t₀, 0) ≠ 0 := by
    intro h3
    have hφd : φ.MDifferentiable (𝓡 3) (𝓡 3) :=
      ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩
    have h4 := mfderiv_comp (t₀, (0 : ℂ)) (hφd.mdifferentiableAt hp)
      ((T.contMDiff_self i).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h4
    obtain ⟨v, hv⟩ := ((hφd.mfderiv_surjective hp).comp (T.mfderiv_self_bijective i (t₀, 0)).2)
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    have h5 : fderiv ℝ (fun q => φ (T i q)) (t₀, 0) v = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) :=
      (DFunLike.congr_fun h4 v).trans hv
    have h6 := ((EuclideanSpace.proj (0 : Fin 3) : _ →L[ℝ] ℝ).hasFDerivAt.comp (t₀, (0 : ℂ))
      ((hΘ hp).differentiableAt (by simp)).hasFDerivAt).fderiv
    have h7 : (0 : ℝ) = (EuclideanSpace.proj (0 : Fin 3) : _ →L[ℝ] ℝ)
      (fderiv ℝ (fun q => φ (T i q)) (t₀, 0) v) := DFunLike.congr_fun (h3.symm.trans h6) v
    rw [h5] at h7
    simp at h7
  filter_upwards [eventually_fderiv_mul_I_ne_zero (hA hp) h0 hd, hsrc] with q hq hqs hw hqF
  obtain ⟨hq0, hq1⟩ := (TopManifold.mem_iff_of_image_source_inter_eq φ h1 hqs).1 hqF
  replace hq1 : 0 < φ (T i q) 1 := hq1.lt_of_ne fun h3 => hw <| by
    obtain ⟨j, s, h4⟩ := mem_iUnion.1
      ((TopManifold.mem_iff_of_image_source_inter_eq φ h2 hqs).2 ⟨hq0, h3.symm⟩)
    rw [← T.core] at h4
    exact (T.injective h4).2.1.symm
  replace hq := hq hw hq0
  let U : Set M := (φ.source ∩ φ ⁻¹' {y | 0 < y 1}) ∩ range (T i)
  have hU : IsOpen U := (φ.isOpen_inter_preimage (isOpen_lt continuous_const
    (EuclideanSpace.proj (1 : Fin 3) : _ →L[ℝ] ℝ).continuous)).inter (T.isOpenMap i).isOpen_range
  have hf : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ (fun x => φ x 0) U := fun x hx =>
    ((EuclideanSpace.proj (0 : Fin 3) : _ →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt.comp x
      (contMDiffAt_of_mem_maximalAtlas hφ hx.1.1)).contMDiffWithinAt
  have hh : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ (fun x => ‖g x‖ ^ 2 - ‖q.2‖ ^ 2) U := by
    rintro _ ⟨-, p, rfl⟩
    exact (((contDiff_norm_sq ℝ).sub contDiff_const).contMDiff.contMDiffAt.comp _
      (hg i p).2).contMDiffWithinAt
  have hqU : T i q ∈ U := ⟨⟨hqs, hq1⟩, mem_range_self q⟩
  have hchain {f : M → ℝ} (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ f U) (y : ℝ × ℂ) :
      mfderiv (𝓡 3) 𝓘(ℝ) f (T i q) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) q y) =
        fderiv ℝ (f ∘ T i) q y := by
    have h3 := mfderiv_comp q ((hf.contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp))
      ((T.contMDiff_self i).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h3
    exact (DFunLike.congr_fun h3 y).symm
  have hN z : fderiv ℝ ((fun x => ‖g x‖ ^ 2 - ‖q.2‖ ^ 2) ∘ T i) q (0, z) =
      2 * (q.2.re * z.re + q.2.im * z.im) := by
    have h3 : (fun x => ‖g x‖ ^ 2 - ‖q.2‖ ^ 2) ∘ T i = fun p => ‖p.2‖ ^ 2 - ‖q.2‖ ^ 2 :=
      funext fun p => by simp only [Function.comp_apply, (hg i p).1]
    rw [h3, ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).norm_sq.sub_const _).fderiv]
    simp [Complex.inner]
    ring
  -- a tangent vector of the surface that is not tangent to the torus
  obtain ⟨z, hz, hz'⟩ : ∃ z, fderiv ℝ A q (0, z) = 0 ∧ q.2.re * z.re + q.2.im * z.im ≠ 0 := by
    set c := fderiv ℝ A q (0, q.2) / fderiv ℝ A q (0, q.2 * Complex.I) with hc
    refine ⟨q.2 - c * (q.2 * Complex.I), ?_, ?_⟩
    · have h3 : ((0 : ℝ), q.2 - c * (q.2 * Complex.I)) =
          ((0 : ℝ), q.2) - c • ((0 : ℝ), q.2 * Complex.I) := by simp
      rw [h3, map_sub, map_smul, smul_eq_mul, hc, div_mul_cancel₀ _ hq, sub_self]
    · have h3 : q.2.re * (q.2 - c * (q.2 * Complex.I)).re + q.2.im *
          (q.2 - c * (q.2 * Complex.I)).im = Complex.normSq q.2 := by
        simp [Complex.normSq_apply]
        ring
      rw [h3]
      exact (Complex.normSq_pos.2 hw).ne'
  obtain ⟨ψ, hψ, hqψ, hψU, hψx⟩ := Manifold.exists_mem_maximalAtlas_of_mfderiv hU hqU hf hh
    (v := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) q (0, q.2 * Complex.I))
    (w := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) q (0, z))
    (fun h3 => hq ((hchain hf _).symm.trans h3)) ((hchain hf _).trans hz)
    (fun h3 => hz' (by
      have h4 : (0 : ℝ) = _ := h3.symm.trans ((hchain hh _).trans (hN z))
      linarith))
  refine ⟨ψ, hψ, hqψ, fun x hx => (hψU hx).2, fun p hp => ⟨?_, ?_⟩, ?_⟩
  · rw [(hψx _ hp).1, TopManifold.mem_iff_of_image_source_inter_eq φ h1 (hψU hp).1.1]
    exact and_iff_left (hψU hp).1.2.le
  · rw [(hψx _ hp).2, (hg i p).1]
  · have h3 : HasDerivAt (fun θ : ℝ => (q.1, q.2 * (Circle.exp θ : ℂ))) ((0 : ℝ), q.2 * Complex.I)
        (0 : ℝ) := by
      have h4 := (hasDerivAt_cexp_mul_I 0).const_mul q.2
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h4
      simpa only [Circle.coe_exp] using HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) q.1) h4
    have h4 : (q.1, q.2 * (Circle.exp 0 : ℂ)) = q := by simp
    have h5 : (fun θ : ℝ => ψ (T i (q.1, q.2 * Circle.exp θ)) 0) =ᶠ[𝓝 0]
        fun θ : ℝ => A (q.1, q.2 * Circle.exp θ) := by
      have h6 : ContinuousAt (fun θ : ℝ => T i (q.1, q.2 * Circle.exp θ)) 0 :=
        (T.continuous i).continuousAt.comp h3.continuousAt
      filter_upwards [h6.eventually (ψ.open_source.mem_nhds (by simpa only [h4] using hqψ))]
        with θ hθ
      exact (hψx _ hθ).1
    have h6 := ((hA hqs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h3
      h4.symm
    rw [h5.deriv_eq]
    exact h6.deriv.trans_ne hq

/-- **A spanning surface is a surface in the exterior** of all thin enough tubes. -/
theorem _root_.Knot.Link.IsSpanningSurface.eventually_isExteriorSurface (hF : L.IsSpanningSurface F)
    (T : Tube L) : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ hr : r ≠ 0,
      (T.scale r hr).IsExteriorSurface (F ∩ (T.scale r hr).exterior) := by
  have := L.t2Space
  let C (i : Fin n) (t : ℝ) (w : ℂ) : Prop := ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M,
    T i (t, w) ∈ φ.source ∧ φ.source ⊆ range (T i) ∧
      (∀ p, T i p ∈ φ.source → (T i p ∈ F ↔ φ (T i p) 0 = 0) ∧
        φ (T i p) 1 = ‖p.2‖ ^ 2 - ‖w‖ ^ 2) ∧
      deriv (fun θ : ℝ => φ (T i (t, w * Circle.exp θ)) 0) 0 ≠ 0
  have hC : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ i t, w ≠ 0 → T i (t, w) ∈ F → C i t w := by
    refine eventually_all.2 fun i => ?_
    have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), w ≠ 0 → T i (t, w) ∈ F →
        C i t w := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t₀ _ => ?_
      have h2 : Tendsto Prod.swap (𝓝 ((0 : ℂ), t₀)) (𝓝 (t₀, 0)) := continuous_swap.tendsto _
      exact h2.eventually (exists_eventually_chart hF T i t₀)
    filter_upwards [h1] with w hw t
    have hper : Function.Periodic (fun (t : ℝ) (w : ℂ) => T i (t, w)) (2 * Real.pi) :=
      fun t => funext fun w => T.periodic i t w
    obtain ⟨s, hs, hst⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos t
    have hst' w : T i (t, w) = T i (s, w) := congrFun hst w
    simp only [C, hst']
    exact hw s (Ico_subset_Icc_self hs)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hC
  filter_upwards [Ioo_mem_nhdsGT hε, Checks.SpanningExterior.eventually_existsUnique_meridian hF T]
    with r hr hmer hr0
  have hE {i t} {w : ℂ} : T i (t, w) ∈ (T.scale r hr0).exterior ↔ r ≤ ‖w‖ := by
    have h1 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0
    have h2 : T i (t, w) = T.scale r hr0 i (t, (r : ℂ)⁻¹ * w) := by
      rw [T.scale_apply, mul_inv_cancel_left₀ h1]
    rw [h2, (T.scale r hr0).apply_mem_exterior_iff, norm_mul, norm_inv,
      Complex.norm_of_nonneg hr.1.le, le_inv_mul_iff₀ hr.1, mul_one]
  have hLE {x} (hx : x ∈ L.carrier) : x ∉ (T.scale r hr0).exterior := by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    rw [← T.core, hE, norm_zero]
    exact hr.1.not_ge
  have hn (u : Circle) : ‖(r * u : ℂ)‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr.1.le]
  refine ⟨hF.1.inter_right (T.scale r hr0).isClosed_exterior, inter_subset_right, fun p hp => ?_,
    fun p hp => ?_, fun i t => ?_, fun i t u hu => ?_⟩
  · -- a component that misses the tori is one of the whole surface, so meets the link
    have hK : IsPreconnected (connectedComponentIn F p) := isPreconnected_connectedComponentIn
    have hKc : IsClosed (connectedComponentIn F p) := isClosed_of_closure_subset
      (hK.closure.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hp.1))
        (closure_minimal (connectedComponentIn_subset F p) hF.1.isClosed))
    obtain ⟨q, hq, hqL⟩ := hF.2.1 p hp.1
    obtain ⟨C, hCE, hC, hpC, x, hxC, hx⟩ := hK.exists_isPreconnected_subset_of_isCompact
      (P := connectedComponentIn F p ∩ (T.scale r hr0).exterior)
      (O := interior (T.scale r hr0).exterior)
      ((hF.1.of_isClosed_subset hKc (connectedComponentIn_subset F p)).inter_right
        (T.scale r hr0).isClosed_exterior) inter_subset_left isOpen_interior
      (inter_subset_inter_right _ interior_subset) (fun h1 => hLE hqL (h1 hq).2)
      ⟨mem_connectedComponentIn hp.1, hp.2⟩
    refine ⟨x, hC.subset_connectedComponentIn hpC (hCE.trans (inter_subset_inter_left _
      (connectedComponentIn_subset F p))) hxC, ?_⟩
    rw [← (T.scale r hr0).exterior_inter_closedTube]
    rw [(T.scale r hr0).interior_exterior, notMem_compl_iff] at hx
    exact ⟨(hCE hxC).2, hx⟩
  · have h1 : p ∉ (T.scale r hr0).closedTube := by
      rw [(T.scale r hr0).closedTube_eq]
      exact fun h2 => h2.elim hp.1.2 hp.2
    have h2 : (T.scale r hr0).closedTubeᶜ ⊆ (T.scale r hr0).exterior :=
      (T.scale r hr0).interior_exterior ▸ interior_subset
    refine IsSurfaceAt.of_inter_eq (T.scale r hr0).isClosed_closedTube.isOpen_compl h1 ?_
      (hF.2.2.1 p ⟨hp.1.1, fun h2 => hLE h2 hp.1.2⟩)
    rw [inter_assoc, inter_eq_self_of_subset_right h2]
  · simp only [mem_inter_iff, T.scale_apply, hE, hn, le_refl, and_true]
    exact hmer i t
  · obtain ⟨φ, hφ, h1, h2, h3, h4⟩ := hball (y := r * u)
      (by rw [dist_zero_right, hn]; exact hr.2) i t
      (norm_ne_zero_iff.1 (by rw [hn]; exact hr0)) hu.1
    refine ⟨φ, hφ, h1, TopManifold.image_source_inter_eq_of_mem_iff _ _ _ fun x hx => ?_,
      TopManifold.image_source_inter_eq_of_mem_iff _ _ _ fun x hx => ?_, ?_⟩
    · obtain ⟨⟨s, v⟩, rfl⟩ := h2 hx
      rw [mem_inter_iff, hE, (h3 _ hx).1, mem_ofPred_eq, (h3 _ hx).2, hn, sub_nonneg,
        sq_le_sq₀ hr.1.le (norm_nonneg _)]
    · obtain ⟨⟨s, v⟩, rfl⟩ := h2 hx
      rw [hE, mem_ofPred_eq, (h3 _ hx).2, hn, sub_nonneg, sq_le_sq₀ hr.1.le (norm_nonneg _)]
    · simp only [T.scale_apply, Circle.coe_mul, ← mul_assoc]
      exact h4

end Knot.Tube
