/-
Smoothness of twisted curves up to the boundary.
-/
import Canon.Lemmas.BorderedFloer.CurveRegularity
import Canon.Lemmas.FloerAnalysis.CPT.DiagramTarget
import Canon.Lemmas.FloerAnalysis.REG.EdgeRegularity
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Inside.Moving

/-!
# Regularity of twisted curves at the boundary

Near a boundary point that is no puncture the surface projection `u` of a twisted curve obeys a
fixed boundary condition.  In a chart that straightens the curve of the diagram there, the equation
of the twisted map becomes `∂f/∂s + A (z, f) ∂f/∂t = B (z, f)` for `u`, with a complex structure `A`
and an inhomogeneous term `B` made of the drift of the twist, both smooth up to the edge.  So the
regularity theory at an edge applies.

## Main results

* `BorderedFloer.Isotopy.Twist.contMDiffWithinAt_halfPlane`: regularity in a half plane.
* `BorderedFloer.Isotopy.IsCurveData.contMDiffAt_strip`,
  `BorderedFloer.Isotopy.IsCurveData.contMDiffAt_surface`: regularity of a twisted curve.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis EuclideanHalfSpace DiscBranchedCover

noncomputable section

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k}

namespace Twist

variable {H : AnalyticBorderedDiagram Z} (T : Twist H) {φ : OpenPartialHomeomorph H.Surface ℂ}
  {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}

/-- Of an almost complex path the pulled back coefficients are smooth and square to `-1`. -/
theorem pullCoeff_smooth_and_sq (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) :
    ContDiffOn ℝ ∞ (T.pullCoeff φ J) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ φ.target)) ∧
      ∀ z, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ φ.target, ∀ v,
        T.pullCoeff φ J (z, s, y) (T.pullCoeff φ J (z, s, y) v) = -v := by
  refine ⟨?_, fun z s hs y hy v => chartCoeff_sq hφ hy
    (fun v => T.pull_sq (fun v => hJ.1 s hs _ v) v) v⟩
  have h := T.contDiffOn_pullCoeff_family (B := ℝ) (P := fun _ => J) (U := univ)
    (fun x₀ => ((isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJ).2 x₀).comp
      contDiffOn_snd fun _ h => h.2) hφ
  exact h.comp (contDiff_const.prodMk contDiff_id).contDiffOn (f := fun q => ((0 : ℝ), q))
    fun q hq => ⟨mem_univ _, hq⟩

/-- A complex structure of the plane carries no non-zero real number to a real number. -/
theorem eq_zero_of_im_eq_zero {A : ℂ →L[ℝ] ℂ} (hA : ∀ v, A (A v) = -v) {v : ℂ} (h1 : v.im = 0)
    (h2 : (A v).im = 0) : v = 0 := by
  have hv : v = v.re • (1 : ℂ) := Complex.ext (by simp) (by simpa using h1)
  by_contra hne
  have hre : v.re ≠ 0 := fun h => hne (by rw [hv, h, zero_smul])
  obtain ⟨c, hc⟩ : ∃ c : ℝ, A v = c • v := ⟨(A v).re / v.re,
    Complex.ext (by simp [div_mul_cancel₀ _ hre]) (by simp [h1, h2])⟩
  have h3 := congrArg Complex.re (hA v)
  rw [hc, map_smul, hc, smul_smul, Complex.smul_re, smul_eq_mul, Complex.neg_re,
    ← neg_one_mul] at h3
  nlinarith [mul_right_cancel₀ hre h3, mul_self_nonneg c]

/-- **Regularity in a half plane.**  Let `u` be continuous on a half disc, smooth inside, and carry
the edge to a set that a chart straightens, and let the twisted map `T (W) u` follow `J` inside.
Then `u` is smooth up to the edge at the centre. -/
theorem contMDiffWithinAt_halfPlane (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) {u : ℂ → H.Surface} {W : ℂ → ℂ}
    {x r : ℝ} (hr : 0 < r) (hx : u x ∈ φ.source)
    (huc : ContinuousOn u (ball (x : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hus : ∀ z ∈ ball (x : ℂ) r, 0 < z.im → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ u z)
    (hW : ContDiffOn ℝ ∞ W (ball (x : ℂ) r))
    (hWI : ∀ z ∈ ball (x : ℂ) r, 0 ≤ z.im → (W z).re ∈ Icc (0 : ℝ) 1)
    (hedge : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → u z ∈ φ.source → (φ (u z)).im = 0)
    (heq : ∀ z ∈ ball (x : ℂ) r, 0 < z.im →
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => T (W y) (u y)) z Complex.I =
        J (W z).re (T (W z) (u z)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => T (W y) (u y)) z (1 : ℂ))) :
    ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ u {z | 0 ≤ z.im} (x : ℂ) := by
  set L : ℝ × ℝ →L[ℝ] ℂ := ((1 : ℝ →L[ℝ] ℝ).smulRight Complex.I).coprod Complex.ofRealCLM with hL
  set ψ : ℝ × ℝ → ℂ := fun p => x + L p with hψ
  have hLp : ∀ p : ℝ × ℝ, L p = p.1 * Complex.I + p.2 := fun p => by
    simp [hL, Complex.real_smul]
  have hψi : ∀ p, (ψ p).im = p.1 := fun p => by simp [hψ, hLp]
  have hψ0 : ψ (0, 0) = x := by simp [hψ, hLp]
  have hψs : ContDiff ℝ ∞ ψ := contDiff_const.add L.contDiff
  -- a rectangle on which the map stays in the chart
  have hcont : ContinuousWithinAt u {z | 0 ≤ z.im} (x : ℂ) :=
    (huc x ⟨mem_ball_self hr, by simp⟩).mono_of_mem_nhdsWithin
      (inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    (hcont.eventually_mem (φ.open_source.mem_nhds hx)))
  set a : ℝ := min (r / 3) (δ / 3)
  have ha : 0 < a := by positivity
  have hψa : ∀ p ∈ closedRect a a, ψ p ∈ ball (x : ℂ) r ∧ 0 ≤ (ψ p).im ∧ u (ψ p) ∈ φ.source := by
    intro p hp
    have h1 : dist (ψ p) x ≤ 2 * a := by
      rw [dist_eq_norm, hψ, add_sub_cancel_left, hLp]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hp.1.1]
      linarith [hp.1.2, abs_le.2 hp.2]
    have h2 : 0 ≤ (ψ p).im := by rw [hψi]; exact hp.1.1
    exact ⟨by rw [mem_ball]; linarith [min_le_left (r / 3) (δ / 3)], h2,
      hδ' (by linarith [min_le_right (r / 3) (δ / 3)]) h2⟩
  have hψo : ∀ p ∈ openRect a a, ψ p ∈ ball (x : ℂ) r ∧ 0 < (ψ p).im ∧ u (ψ p) ∈ φ.source :=
    fun p hp => ⟨(hψa p (openRect_subset_closedRect hp)).1, by rw [hψi]; exact hp.1.1,
      (hψa p (openRect_subset_closedRect hp)).2.2⟩
  obtain ⟨hC, hsq⟩ := T.pullCoeff_smooth_and_sq hJ hφ
  set C : (ℝ × ℝ) × ℂ → ℂ →L[ℝ] ℂ := fun q => T.pullCoeff φ J (W (ψ q.1), (W (ψ q.1)).re, q.2)
  set D : (ℝ × ℝ) × ℂ → ℂ →L[ℝ] ℂ := fun q =>
    (T.driftCoeff φ (W (ψ q.1), q.2)).comp (fderiv ℝ W (ψ q.1))
  have hWψ : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => W (ψ q.1)) (closedRect a a ×ˢ φ.target) :=
    hW.comp (hψs.comp contDiff_fst).contDiffOn fun q hq => (hψa _ hq.1).1
  have hCs : ContDiffOn ℝ ∞ C (closedRect a a ×ˢ φ.target) :=
    hC.comp (hWψ.prodMk ((Complex.reCLM.contDiff.comp_contDiffOn hWψ).prodMk contDiffOn_snd))
      fun q hq => ⟨mem_univ _, hWI _ (hψa _ hq.1).1 (hψa _ hq.1).2.1, hq.2⟩
  have hDs : ContDiffOn ℝ ∞ D (closedRect a a ×ˢ φ.target) :=
    ((T.contDiffOn_driftCoeff hφ).comp (hWψ.prodMk contDiffOn_snd)
      fun q hq => ⟨mem_univ _, hq.2⟩).clm_comp
        ((hW.fderiv_of_isOpen isOpen_ball (by simp)).comp (hψs.comp contDiff_fst).contDiffOn
          fun q hq => (hψa _ hq.1).1)
  have hfψ : ∀ p ∈ openRect a a, ContDiffAt ℝ ∞ (φ ∘ u) (ψ p) := fun p hp =>
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas hφ (hψo p hp).2.2).comp _
      (hus _ (hψo p hp).1 (hψo p hp).2.1))
  obtain ⟨ρ, hρ, hreg⟩ := exists_contDiffOn_closedRect (P := Complex.imCLM) φ.open_target ha ha
    (A := fun q => -C q) (B := fun q => C q (D q 1) - D q Complex.I) (u := fun p => φ (u (ψ p)))
    hCs.neg ((hCs.clm_apply (hDs.clm_apply contDiffOn_const)).sub (hDs.clm_apply contDiffOn_const))
    (fun q hq v => by
      show -C q (-C q v) = -v
      rw [map_neg, neg_neg]
      exact hsq _ _ (hWI _ (hψa _ hq.1).1 (hψa _ hq.1).2.1) _ hq.2 v)
    (fun v h1 h2 => by
      have h00 : ((0 : ℝ), (0 : ℝ)) ∈ closedRect a a := ⟨⟨le_rfl, ha.le⟩, by linarith, ha.le⟩
      refine eq_zero_of_im_eq_zero (A := C ((0, 0), φ (u (ψ (0, 0)))))
        (fun v => hsq _ _ (hWI _ (hψa _ h00).1 (hψa _ h00).2.1) _
          (φ.map_source (hψa _ h00).2.2) v) h1 ?_
      simpa using h2)
    (φ.continuousOn.comp (huc.comp hψs.continuous.continuousOn
      fun p hp => ⟨(hψa p hp).1, (hψa p hp).2.1⟩) fun p hp => (hψa p hp).2.2)
    (fun p hp => φ.map_source (hψa p hp).2.2)
    (fun p hp => ((hfψ p hp).comp p hψs.contDiffAt).contDiffWithinAt)
    (fun p hp => by
      have hd : HasFDerivAt (fun p => φ (u (ψ p))) ((fderiv ℝ (φ ∘ u) (ψ p)).comp L) p :=
        ((hfψ p hp).differentiableAt (by simp)).hasFDerivAt.comp p (L.hasFDerivAt.const_add _)
      have hWd : DifferentiableAt ℝ W (ψ p) :=
        (hW.contDiffAt (isOpen_ball.mem_nhds (hψo p hp).1)).differentiableAt (by simp)
      have h := (T.chart_equation_iff hφ J (W (ψ p)).re
        ((hus _ (hψo p hp).1 (hψo p hp).2.1).mdifferentiableAt (by simp)) hWd (hψo p hp).2.2
          1 Complex.I).1 (heq _ (hψo p hp).1 (hψo p hp).2.1)
      have h1 : L (1, 0) = Complex.I := by simp [hLp]
      have h2 : L (0, 1) = 1 := by simp [hLp]
      simp only [dirDeriv, hd.fderiv, ContinuousLinearMap.comp_apply, h1, h2]
      have h3 : fderiv ℝ (φ ∘ u) (ψ p) Complex.I + D (p, φ (u (ψ p))) Complex.I =
        C (p, φ (u (ψ p))) (fderiv ℝ (φ ∘ u) (ψ p) 1 + D (p, φ (u (ψ p))) 1) := h
      rw [map_add] at h3
      show _ + -C (p, φ (u (ψ p))) _ = _
      linear_combination h3)
    (fun t ht => by
      have h0 : ((0 : ℝ), t) ∈ closedRect a a := ⟨⟨le_rfl, ha.le⟩, ht⟩
      exact hedge _ (hψa _ h0).1 (hψi _) (hψa _ h0).2.2)
  -- back to the half plane
  set χ : ℂ → ℝ × ℝ := fun z => (z.im, z.re - x)
  have hχψ : ∀ z, ψ (χ z) = z := fun z => by apply Complex.ext <;> simp [hψ, χ, hLp]
  have hχs : ContDiff ℝ ∞ χ :=
    Complex.imCLM.contDiff.prodMk (Complex.reCLM.contDiff.sub contDiff_const)
  have hmem : χ ⁻¹' closedRect ρ ρ ∈ 𝓝[{z | 0 ≤ z.im}] (x : ℂ) := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (x : ℂ) hρ), self_mem_nhdsWithin] with z hz hi
    have h1 := (Complex.abs_re_le_norm (z - x)).trans_lt (mem_ball_iff_norm.1 hz)
    have h2 := (Complex.abs_im_le_norm (z - x)).trans_lt (mem_ball_iff_norm.1 hz)
    rw [Complex.sub_re, Complex.ofReal_re] at h1
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
    exact ⟨⟨hi, (abs_lt.1 h2).2.le⟩, abs_le.1 h1.le⟩
  have hχx : χ (x : ℂ) = (0, 0) := by simp [χ]
  have hf : ContDiffWithinAt ℝ ∞ (φ ∘ u) {z | 0 ≤ z.im} (x : ℂ) := by
    refine (ContDiffWithinAt.comp_of_preimage_mem_nhdsWithin (t := closedRect ρ ρ) (x : ℂ)
      (hχx.symm ▸ hreg (0, 0) ⟨⟨le_rfl, hρ.le⟩, ⟨by linarith, hρ.le⟩⟩)
      hχs.contDiffAt.contDiffWithinAt hmem).congr (fun z _ => ?_) ?_ <;>
    simp [hχψ]
  refine ((contMDiffAt_symm_of_mem_maximalAtlas hφ (φ.map_source hx)).comp_contMDiffWithinAt
    (x : ℂ) hf.contMDiffWithinAt).congr_of_eventuallyEq ?_ (φ.left_inv hx).symm
  filter_upwards [hcont.eventually_mem (φ.open_source.mem_nhds hx)] with z hz
  exact (φ.left_inv hz).symm

end Twist

/-- Coordinates that straighten a set give a chart of the surface that does. -/
theorem exists_lineChart {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] {p : S} {A : Set S}
    (h : ∃ G : OpenPartialHomeomorph ℂ ℂ, (0 : ℂ) ∈ G.source ∧ G 0 = chartAt ℂ p p ∧
      G.target ⊆ (chartAt ℂ p).target ∧ ContDiffOn ℝ ∞ G G.source ∧
      ContDiffOn ℝ ∞ G.symm G.target ∧ ∀ z ∈ G.source, (chartAt ℂ p).symm (G z) ∈ A ↔ z.im = 0) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S, p ∈ φ.source ∧
      ∀ a ∈ φ.source, a ∈ A ↔ (φ a).im = 0 := by
  obtain ⟨G, h0, hG0, -, hG, hG', hA⟩ := h
  obtain ⟨h1, h2⟩ := isStraightened_chartAt_trans_symm (P := Complex.imCLM) hG hG'
    (fun z hz => by simpa using hA z hz)
  exact ⟨_, h1, (chartAt_trans_symm_centre h0 (by simpa using hG0)).1, fun a ha => by
    simpa using h2 a ha⟩

namespace IsCurveData

variable {H : TwistedDiagram Z} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] {V : Set H.Surface} {J : H.StructureFamily}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ}

/-- **The projection to the strip is smooth up to the boundary**, away from the punctures at the
ends. -/
theorem contMDiffAt_strip (h : IsCurveData H J x y ρs Pm Pp E u v) {q : X} (hq : q ∉ Pm ∪ Pp) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ v q :=
  have := h.source.2
  CurveRegularity.contMDiffAt_stripMap h.isStripMap hq

/-- **The projection to the surface is smooth up to the boundary**, away from the punctures. -/
theorem contMDiffAt_surface
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : IsCurveData H J x y ρs Pm Pp E u v) {q : X} (hq : q ∉ Pm ∪ Pp ∪ E) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ u q := by
  have := h.source.2
  set e := chartAt (EuclideanHalfSpace 2) q
  have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ _
  have hqe : q ∈ e.source := mem_chart_source _ _
  have ho : IsOpen {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e.target} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_preimage_target e)
  -- inside, untwist
  have hin : ∀ z ∈ {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e.target},
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (u ∘ param e) z := fun z hz => by
    obtain ⟨h1, h2, -⟩ := h.holomorphic e he
    have h3 := (((h2.analyticAt (ho.mem_nhds hz)).contDiffAt
      (n := ∞)).restrict_scalars ℝ).contMDiffAt
    have h4 := (H.twist.contMDiff_inv (v (param e z), H.twist (v (param e z)) (u (param e z)))).comp
      z (h3.prodMk (h1.contMDiffAt (ho.mem_nhds hz)))
    exact h4.congr_of_eventuallyEq (.of_forall fun a => (H.twist.inv_toFun _ _).symm)
  refine CurveRegularity.contMDiffAt_of_param he hqe ?_
  by_cases hb : q ∈ (𝓡∂ 2).boundary X
  swap
  · exact (hin _ ⟨lt_of_le_of_ne (coord_im_nonneg e q) fun h0 =>
      hb ((coord_im_eq_zero_iff he hqe).1 h0.symm), (coord_mem_half e hqe).2⟩).contMDiffWithinAt
  obtain ⟨r₁, hr₁, W, -, -, hW, hWv, -⟩ :=
    h.isStripMap.exists_boundary_extension he hqe hb fun h' => hq (.inl h')
  have hN : {p : X | p ∉ Pm ∪ Pp ∪ E ∧ |(v p).re - (v q).re| < 1} ∈ 𝓝 q := by
    refine inter_mem (h.punctures.1.isClosed.isOpen_compl.mem_nhds hq) ?_
    have hcv : ContinuousAt v q := (h.contMDiffAt_strip fun h' => hq (.inl h')).continuousAt
    exact ((Complex.continuous_re.continuousAt.comp hcv).sub continuousAt_const).abs.eventually_lt
      continuousAt_const (by simp)
  obtain ⟨r₂, hr₂, hd⟩ := exists_half_disc e hqe hN
  have him : (coord e q).im = 0 := (coord_im_eq_zero_iff he hqe).2 hb
  have hx : ((coord e q).re : ℂ) = coord e q := Complex.ext rfl (by simp [him])
  rw [← hx]
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hsub₁ : ∀ z ∈ ball (((coord e q).re : ℂ)) r, z ∈ ball (coord e q) r₁ :=
    fun z hz => by rw [hx] at hz; exact ball_subset_ball (min_le_left _ _) hz
  have hsub₂ : ∀ z ∈ ball (((coord e q).re : ℂ)) r, z ∈ ball (coord e q) r₂ :=
    fun z hz => by rw [hx] at hz; exact ball_subset_ball (min_le_right _ _) hz
  have hU0 : (u ∘ param e) ((coord e q).re : ℂ) = u q := by
    rw [hx, Function.comp_apply, param_coord e hqe]
  -- one of the two boundary conditions holds on the edge, in a chart that straightens it
  obtain ⟨φ, hφ, hφq, hedge⟩ : ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface,
      u q ∈ φ.source ∧ ∀ z ∈ ball (((coord e q).re : ℂ)) r, z.im = 0 →
        (u ∘ param e) z ∈ φ.source → (φ ((u ∘ param e) z)).im = 0 := by
    have hz' : ∀ z ∈ ball (((coord e q).re : ℂ)) r, z.im = 0 →
        |(v (param e z)).re - (v q).re| < 1 ∧
          (((v (param e z)).re = 1 ∧ u (param e z) ∈ H.alphaSet) ∨
            ((v (param e z)).re = 0 ∧ u (param e z) ∈ H.betaSet)) := fun z hz hi => by
      obtain ⟨hzh, hzN, hzb⟩ := hd z (hsub₂ z hz) hi.ge
      exact ⟨hzb, h.boundary _ ⟨(coord_im_eq_zero_iff he (param_mem_source e hzh)).1
        (by rw [coord_param e hzh]; exact hi), hzN⟩⟩
    rcases h.boundary q ⟨hb, hq⟩ with hq1 | hq1
    · obtain ⟨φ, hφ, hφq, hA⟩ := exists_lineChart (CurveRegularity.exists_alphaCoords hq1.2
        fun h' => hq (.inr ((h.eq_puncture_iff q).1 h')))
      refine ⟨φ, hφ, hφq, fun z hz hi hs => (hA _ hs).1 ?_⟩
      obtain ⟨h1, h2 | h2⟩ := hz' z hz hi
      · exact h2.2
      · rw [h2.1, hq1.1] at h1; norm_num at h1
    · obtain ⟨φ, hφ, hφq, hA⟩ := exists_lineChart (CurveRegularity.exists_betaCoords hq1.2)
      refine ⟨φ, hφ, hφq, fun z hz hi hs => (hA _ hs).1 ?_⟩
      obtain ⟨h1, h2 | h2⟩ := hz' z hz hi
      · rw [h2.1, hq1.1] at h1; norm_num at h1
      · exact h2.2
  refine H.twist.contMDiffWithinAt_halfPlane hJ.1 hφ (W := W) hr (by rwa [hU0])
    (fun z hz => (h.continuous.1.continuousAt.comp ((continuousOn_param e).continuousAt
        ((isOpen_preimage_target e).mem_nhds (hd z (hsub₂ z hz.1) hz.2).1.2))).continuousWithinAt)
    (fun z hz hi => hin z ⟨hi, (hd z (hsub₂ z hz) hi.le).1.2⟩)
    (fun z hz => (((hW.analyticAt (isOpen_ball.mem_nhds (hsub₁ z hz))).contDiffAt
        (n := ∞)).restrict_scalars ℝ).contDiffWithinAt)
    (fun z hz hi => ?_) hedge fun z hz hi => ?_
  · rw [(hWv z (hsub₁ z hz) hi).2.2]
    exact h.strip _ (hWv z (hsub₁ z hz) hi).2.1
  · have h1 := (h.holomorphic e he).2.2 z ⟨hi, (hd z (hsub₂ z hz) hi.le).1.2⟩
    have h2 : (fun y => H.twist (W y) ((u ∘ param e) y)) =ᶠ[𝓝 z]
        fun y => H.twist (v (param e y)) ((u ∘ param e) y) := by
      filter_upwards [isOpen_ball.mem_nhds (hsub₁ z hz),
        (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hi] with y hy hyi
      rw [(hWv y hy (le_of_lt hyi)).2.2]
    rw [h2.mfderiv_eq, (hWv z (hsub₁ z hz) hi.le).2.2]
    exact h1

end IsCurveData

end BorderedFloer.Isotopy
