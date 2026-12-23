/-
Velocities of the values of moving families near a point.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.CentredMotion
import Canon.Lemmas.BorderedFloer.Strips.Gluing.ModelMotion
import Canon.Lemmas.BorderedFloer.Strips.Gluing.KernelMotion

/-!
# Velocities near a point

The values inside of a path of families with a velocity, read in any chart, have a difference
quotient with a limit as the time and the point move together, and so do the deformed projections
of a path of parameters.

## Main results

* `FloerTheory.BorderedNice.tendsto_slope_comp`: composition with a smooth map.
* `FloerTheory.BorderedNice.exists_tendsto_slope_curve`: the values.
* `FloerTheory.BorderedNice.tendsto_slope_deform`: the projections.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer BorderedFloer BorderedFloer.Strips FloerAnalysis StripCover

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerTheory.BorderedNice

/-- **The quotient of a composite**: if two moving values tend to one point and their difference
over the time has a limit, so have their images under a strictly differentiable map. -/
theorem tendsto_slope_comp {F G T : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G} {D : F →L[ℝ] G} {x : F}
    (hg : HasStrictFDerivAt g D x) {l : Filter T} {A B : T → F} {σ : T → ℝ} {a : F}
    (hA : Tendsto A l (𝓝 x)) (hB : Tendsto B l (𝓝 x))
    (h : Tendsto (fun t => (σ t)⁻¹ • (A t - B t)) l (𝓝 a)) :
    Tendsto (fun t => (σ t)⁻¹ • (g (A t) - g (B t))) l (𝓝 (D a)) := by
  set M := ‖a‖ + 1
  have hM : ∀ᶠ t in l, ‖(σ t)⁻¹ • (A t - B t)‖ < M :=
    h.norm.eventually (eventually_lt_nhds (show ‖a‖ < M by simp [M]))
  have hrem : Tendsto (fun t => (σ t)⁻¹ • (g (A t) - g (B t) - D (A t - B t))) l (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    have ho := (hA.prodMk_nhds hB).eventually
      (hg.isLittleO.def (div_pos hη (show 0 < M by positivity)))
    filter_upwards [ho, hM] with t h1 h2
    rw [dist_zero_right, norm_smul]
    calc ‖(σ t)⁻¹‖ * ‖g (A t) - g (B t) - D (A t - B t)‖
        ≤ ‖(σ t)⁻¹‖ * (η / M * ‖A t - B t‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = η / M * ‖(σ t)⁻¹ • (A t - B t)‖ := by rw [norm_smul]; ring
      _ < η / M * M := mul_lt_mul_of_pos_left h2 (by positivity)
      _ = η := div_mul_cancel₀ _ (by positivity)
  have := hrem.add ((D.continuous.tendsto a).comp h)
  simp only [zero_add, Function.comp_apply, map_smul, ← smul_add, sub_add_cancel] at this
  exact this

/-- The quotient of a path with a velocity. -/
theorem tendsto_slope_fst {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] {e : ℝ → F} {e' : F} (he : HasDerivAt e e' 0) {r : X} :
    Tendsto (fun t : ℝ × X => (t.1⁻¹ • (e t.1 - e 0), t.2)) (𝓝[≠] (0 : ℝ) ×ˢ 𝓝 r)
      (𝓝 (e', r)) := by
  have h : Tendsto (fun s : ℝ => s⁻¹ • (e s - e 0)) (𝓝[≠] 0) (𝓝 e') := by
    simpa using he.tendsto_slope_zero
  exact (h.comp tendsto_fst).prodMk_nhds tendsto_snd

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
  (hp : 2 < p) (hp' : p ≠ ⊤) {δ δ' : ℝ} (hδ : M.IsChangeRadius δ) (hδ' : 0 ≤ δ') (hlt : δ' < δ)
  {η₀ : Fin M.cover.size → TR.StripSections 1 p}
  (hη₀ : ∀ i x, ‖CR.rep (Linear.combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ δ')

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- The reading of the values in a chart is strictly differentiable at a point inside. -/
theorem hasStrictFDerivAt_reading {i : Fin M.cover.size} {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ M.offEast i)
    {w : Fin 1 → ℂ} (hw : ‖w‖ < M.radius) {ψ : OpenPartialHomeomorph H.Surface ℂ}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
    (hψw : M.point i (chartPoint (M.cover.chart i) x₀) w ∈ ψ.source) :
    let G := fun b : (ℝ × ℝ) × (Fin 1 → ℂ) =>
      ψ ((M.cover.readingChart i).symm (scalarEquiv (M.fibre i b.1 b.2)))
    HasStrictFDerivAt G (fderiv ℝ G (x₀, w)) (x₀, w) := by
  intro G
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  let R := M.cover.readingChart i
  have hR : R ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface :=
    R.mem_maximalAtlas_of_contMDiffOn (M.cover.contMDiffOn_readingChart i).1
      (M.cover.contMDiffOn_readingChart i).2
  have hmem : M.point i (chartPoint (M.cover.chart i) x₀) w ∈ R.source :=
    M.point_mem (M.of_mem_offEast hx₀).2.1 hw
  have hbase : scalarEquiv (M.fibre i x₀ w) =
      R (M.point i (chartPoint (M.cover.chart i) x₀) w) := M.scalarEquiv_fibre i x₀ w
  have hfib : ContDiffAt ℝ ∞ (fun b : (ℝ × ℝ) × (Fin 1 → ℂ) =>
      scalarEquiv (M.fibre i b.1 b.2)) (x₀, w) :=
    scalarEquiv.contDiff.contDiffAt.comp _ ((M.fibre_facts i).1.contDiffAt
      (((M.isOpen_offEast i).prod isOpen_ball).mem_nhds ⟨hx₀, mem_ball_zero_iff.2 hw⟩))
  have h1 : ContDiffAt ℝ ∞ (fun z => ψ (R.symm z))
      (R (M.point i (chartPoint (M.cover.chart i) x₀) w)) :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas hψ
      (by rw [R.left_inv hmem]; exact hψw)).comp _
        ((contMDiffOn_symm_of_mem_maximalAtlas hR).contMDiffAt
          (R.open_target.mem_nhds (R.map_source hmem))))
  rw [← hbase] at h1
  exact (h1.comp (x₀, w) hfib).hasStrictFDerivAt (by simp)

include hp hp' hδ hδ' hlt hη₀ in
/-- **The velocity of the values** at a point inside, as the time and the point move together. -/
theorem exists_tendsto_slope_curve {η : ℝ → Fin M.cover.size → TR.StripSections 1 p}
    {η' : Fin M.cover.size → TR.StripSections 1 p} (hη : HasDerivAt η η' 0) (h0 : η 0 = η₀)
    {r₀ : X} (hrb : r₀ ∉ (𝓡∂ 2).boundary X) (hrE : r₀ ∉ E)
    {ψ : OpenPartialHomeomorph H.Surface ℂ}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) (hψr : M.curve η₀ r₀ ∈ ψ.source) :
    ∃ h : ℂ, Tendsto (fun t : ℝ × X => t.1⁻¹ • (ψ (M.curve (η t.1) t.2) - ψ (M.curve η₀ t.2)))
      (𝓝[≠] (0 : ℝ) ×ˢ 𝓝 r₀) (𝓝 h) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have hrP : r₀ ∉ Pm ∪ Pp := fun h => hrb (hv.subset_boundary h)
  obtain ⟨i, hqi, hψi⟩ := M.exists_psi_ne_zero hrP
  let c := M.cover.chart i
  let x₀ := Complex.equivRealProdCLM (c.toFun r₀)
  have hre : (c.toFun r₀).re ∈ Ioo (0 : ℝ) 1 :=
    not_not.1 fun h' => hrb ((c.mem_boundary_iff r₀ hqi).2 h')
  have hcp : chartPoint c x₀ = r₀ := M.chartPoint_coord hqi
  have hx₀ : x₀ ∈ M.offEast i := by
    refine ⟨⟨?_, (M.coord_mem hqi).2⟩, by show chartPoint c x₀ ∉ E; rwa [hcp]⟩
    rw [mem_interior_iff_mem_nhds]
    exact mem_of_superset (((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage continuous_fst).mem_nhds
      hre) fun a ha => ⟨Ioo_subset_Icc_self ha, mem_univ _⟩
  obtain ⟨P', hP'def⟩ : ∃ P' : (Fin M.cover.size → TR.StripSections 1 p) → X → (Fin 1 → ℂ),
      ∀ ζ q, P' ζ q = M.cover.patch (M.cover.frameChange M.centre) ζ i q :=
    ⟨_, fun _ _ => rfl⟩
  have hev := M.eventually_curve_eq hv hbd hp hp' hδ hδ' hlt hη₀
  have hw₀ : ‖P' η₀ r₀‖ < M.radius :=
    hP'def η₀ r₀ ▸ ((hev.self_of_nhds i r₀ hqi).2 hψi).trans_le hδ.le_radius
  let R := M.cover.readingChart i
  let G : (ℝ × ℝ) × (Fin 1 → ℂ) → ℂ := fun b => ψ (R.symm (scalarEquiv (M.fibre i b.1 b.2)))
  have hG : ∀ q w, q ∈ c.source → ‖w‖ < M.radius →
      G (Complex.equivRealProdCLM (c.toFun q), w) = ψ (M.point i q w) := by
    intro q w hq hw
    show ψ (R.symm (scalarEquiv (M.fibre i (Complex.equivRealProdCLM (c.toFun q)) w))) = _
    rw [M.scalarEquiv_fibre, show chartPoint (M.cover.chart i) _ = q from M.chartPoint_coord hq]
    exact congrArg ψ (R.left_inv (M.point_mem hq hw))
  have hcurve₀ : M.curve η₀ r₀ = M.point i r₀ (P' η₀ r₀) :=
    (hev.self_of_nhds i r₀ hqi).1.trans (by rw [hP'def])
  have hGd : HasStrictFDerivAt G (fderiv ℝ G (x₀, P' η₀ r₀)) (x₀, P' η₀ r₀) := by
    have h := hasStrictFDerivAt_reading M hx₀ hw₀ hψ (by rw [hcp]; exact hcurve₀ ▸ hψr)
    exact h
  set l := 𝓝[≠] (0 : ℝ) ×ˢ 𝓝 r₀
  have hpatch : ∀ ζ : Fin M.cover.size → TR.StripSections 1 p, ContinuousAt
      (fun a : (Fin M.cover.size → TR.StripSections 1 p) × X => P' a.1 a.2) (ζ, r₀) := fun ζ => by
    simp only [hP'def]
    exact (M.cover.continuousOn_patch (M.isFrame hbd hv) hp hp' i).continuousAt
      ((isOpen_univ.prod c.open_source).mem_nhds ⟨mem_univ _, hqi⟩)
  have hηt : Tendsto (fun t : ℝ × X => (η t.1, t.2)) l (𝓝 (η₀, r₀)) :=
    Tendsto.prodMk_nhds (((h0 ▸ hη.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).comp
      tendsto_fst) tendsto_snd
  have hct : Tendsto (fun t : ℝ × X => Complex.equivRealProdCLM (c.toFun t.2)) l (𝓝 x₀) :=
    ((Complex.equivRealProdCLM.continuous.continuousAt.comp
      (c.continuousOn_toFun.continuousAt (c.open_source.mem_nhds hqi))).tendsto).comp tendsto_snd
  have hP1 : Tendsto (fun t : ℝ × X => P' (η t.1) t.2) l (𝓝 (P' η₀ r₀)) :=
    (hpatch η₀).tendsto.comp hηt
  have hP0 : Tendsto (fun t : ℝ × X => P' η₀ t.2) l (𝓝 (P' η₀ r₀)) :=
    (hpatch η₀).tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_snd)
  have hsrc : ∀ᶠ t : ℝ × X in l, t.2 ∈ c.source :=
    tendsto_snd.eventually (c.open_source.mem_nhds hqi)
  have hslope : Tendsto (fun t : ℝ × X => t.1⁻¹ •
      ((Complex.equivRealProdCLM (c.toFun t.2), P' (η t.1) t.2) -
        (Complex.equivRealProdCLM (c.toFun t.2), P' η₀ t.2))) l
      (𝓝 ((0 : ℝ × ℝ), P' η' r₀)) := by
    have hη' : Tendsto (fun t : ℝ × X => (t.1⁻¹ • (η t.1 - η 0), t.2)) l (𝓝 (η', r₀)) :=
      tendsto_slope_fst hη
    have hP' : Tendsto (fun t : ℝ × X => P' (t.1⁻¹ • (η t.1 - η 0)) t.2) l (𝓝 (P' η' r₀)) :=
      (hpatch η').tendsto.comp hη'
    have hzero : Tendsto (fun _ : ℝ × X => (0 : ℝ × ℝ)) l (𝓝 0) := tendsto_const_nhds
    have hpr := hzero.prodMk_nhds hP'
    refine Filter.Tendsto.congr' ?_ hpr
    filter_upwards [hsrc] with t ht
    obtain ⟨T, hT⟩ := M.cover.exists_patchEval (M.cover.frameChange M.centre) hp hp' ht
    refine Prod.ext (by simp) ?_
    simp only [hP'def, Prod.smul_snd, Prod.snd_sub, ← hT, map_smul, map_sub, h0]
  refine ⟨_, (tendsto_slope_comp hGd (hct.prodMk_nhds hP1) (hct.prodMk_nhds hP0) hslope).congr' ?_⟩
  filter_upwards [hsrc, hP1.norm.eventually (eventually_lt_nhds hw₀),
    hP0.norm.eventually (eventually_lt_nhds hw₀),
    ((continuous_fst.tendsto (η₀, r₀)).comp hηt).eventually hev] with t ht h1 h2 h3
  rw [hG _ _ ht h1, hG _ _ ht h2]
  show _ = t.1⁻¹ • (ψ (M.curve (η t.1) t.2) - ψ (M.curve η₀ t.2))
  have h3' : M.curve (η t.1) t.2 = M.point i t.2 (P' (η t.1) t.2) :=
    (h3 i t.2 ht).1.trans (by rw [hP'def]; rfl)
  rw [h3', (hev.self_of_nhds i t.2 ht).1, hP'def η₀]

include hv in
omit [CompactSpace X] in
/-- **The velocity of the deformed projection**, as the time and the point move together. -/
theorem tendsto_slope_deform {b : ℝ → M.data.Parameter} {b' : M.data.Parameter}
    (hb : HasDerivAt b b' 0) (hb0 : b 0 = 0) {r₀ : X} (hr₀ : r₀ ∉ Pm ∪ Pp) :
    Tendsto (fun t : ℝ × X => t.1⁻¹ • (M.data.deform (b t.1) t.2 - v t.2))
      (𝓝[≠] (0 : ℝ) ×ˢ 𝓝 r₀) (𝓝 (M.data.deform b' r₀ - v r₀)) := by
  have hlin : ∀ (t : ℝ) (e : M.data.Parameter) q,
      M.data.deform (t • e) q - v q = t • (M.data.deform e q - v q) :=
    fun t e q => by simpa using deform_smul_add M.data q e 0 t
  have hopen : IsOpen (Pm ∪ Pp)ᶜ := hv.finite.isClosed.isOpen_compl
  -- the linear part is continuous at the point
  have hcont : ContinuousAt (fun q => M.data.deform b' q - v q) r₀ := by
    obtain ⟨t, ht0, htc⟩ : ∃ t : ℝ, t ≠ 0 ∧ ContinuousOn (M.data.deform (t • b')) (Pm ∪ Pp)ᶜ := by
      have hsc : Tendsto (fun t : ℝ => t • b') (𝓝[≠] 0) (𝓝 0) :=
        ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ b')).mono_left
          nhdsWithin_le_nhds
      obtain ⟨t, ⟨C, -, hC⟩, ht0⟩ := ((hsc.eventually (M.data.eventually_exists_adapted hv)).and
        self_mem_nhdsWithin).exists
      exact ⟨t, ht0, @IsStripMap.continuousOn X _ C _ _ _ hC⟩
    have h1 : ContinuousAt (fun q => t⁻¹ • (M.data.deform (t • b') q - v q)) r₀ :=
      ((htc.continuousAt (hopen.mem_nhds hr₀)).sub
        (hv.continuousOn.continuousAt (hopen.mem_nhds hr₀))).const_smul t⁻¹
    simpa only [hlin, smul_smul, inv_mul_cancel₀ ht0, one_smul] using h1
  obtain ⟨C, hC⟩ := M.data.exists_norm_deform_sub_le
  have hb1 : Tendsto (fun t : ℝ × X => (t.1⁻¹ • (b t.1 - b 0), t.2)) (𝓝[≠] (0 : ℝ) ×ˢ 𝓝 r₀)
      (𝓝 (b', r₀)) := tendsto_slope_fst hb
  have hdiff : Tendsto (fun t : ℝ × X => M.data.deform (t.1⁻¹ • (b t.1 - b 0)) t.2 -
      M.data.deform b' t.2) (𝓝[≠] (0 : ℝ) ×ˢ 𝓝 r₀) (𝓝 0) := by
    refine squeeze_zero_norm (fun t => hC _ _ _) ?_
    simpa using ((((continuous_fst.tendsto _).comp hb1).sub_const b').norm).const_mul C
  have h := hdiff.add ((hcont.tendsto).comp tendsto_snd)
  rw [zero_add] at h
  refine h.congr fun t => ?_
  rw [Function.comp_apply, ← add_sub_assoc, sub_add_cancel, hlin, hb0, sub_zero]

end FloerTheory.BorderedNice
