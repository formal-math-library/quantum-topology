/-
The derivative of the glued equation of a model near a twisted curve on test maps of one chart.
-/
import Canon.Lemmas.BorderedFloer.Strips.Transversality.ModelTests
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.ModelOperator
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Transversality.ModelCharts

/-!
# Test maps in a model

At a zero of a model near a twisted curve the derivatives of the equations of two charts transport
into each other by the frames of values.  So the derivative of the glued equation on the section of
a test map is the class of the image under the operator of the chart, and its derivative in a
direction of perturbation that changes the equation in one chart only is the class of that change.

## Main results

* `BorderedFloer.Isotopy.CurveModel.changeMap_eq_valueFrame`: the change of the equations.
* `BorderedFloer.Isotopy.CurveModel.exists_fderiv_eq_test`: the derivative on test sections.
* `BorderedFloer.Isotopy.CurveModel.directionValue_eq_test`: the derivative in a direction.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover
open StableMappingClass.Moduli BorderedRiemannSurface
open Complex (I)

noncomputable section

namespace BorderedFloer.Isotopy

open Strips Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The difference of two glued equations at one family. -/
private theorem gluedMap_sub {ι : Type*} [Fintype ι] {Q : Type} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] (r G : ι → ι → Transfer d) (a a' : ι → TR.LeadCoeff d Q)
    (b b' : ι → TR.ZeroCoeff d Q) (z : Q × (ι → TR.StripSections d p)) :
    gluedMap r G a b z - gluedMap r G a' b' z = combineValue G p fun j =>
      TR.stripMap (a j) (b j) (readAt r j z) - TR.stripMap (a' j) (b' j) (readAt r j z) :=
  (map_sub (combineValue G p) _ _).symm

/-- The commutator with zero vanishes. -/
private theorem zero_commutator (L : ℂ →L[ℝ] ℂ) (w : ℂ) :
    (0 : ℂ →L[ℝ] ℂ) (L w) - L ((0 : ℂ →L[ℝ] ℂ) w) = 0 := by
  simp

/-- A property of almost all points holds at almost all of their preimages in the region. -/
private theorem ae_of_ae (τ : Transfer d) {P : ℝ × ℝ → Prop}
    (h : ∀ᵐ y ∂volume.restrict strip, P y) :
    ∀ᵐ x ∂volume.restrict strip, x ∈ τ.region → P (holoMap τ.map x) := by
  filter_upwards [τ.ae_comp_of_mem_region (g := fun _ => True)
    (show P =ᵐ[volume.restrict strip] fun _ => True from h.mono fun y hy => eq_true hy)]
    with x hx hr
  exact (hx hr).mpr trivial

namespace CurveModel

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)
  {Js : H.StructureFamily} {g₁ g₂ : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {η : Fin M.cover.size → TR.StripSections 1 p}
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
  (hK : M.cover.IsFibreStructure (M.cover.frameChange M.centre) (M.valueStructure η))

include hv hbd hK in
omit [CompactSpace X] in
/-- **The change of the equations** at a family is the change of values by the frames of the
structures along it. -/
theorem changeMap_eq_valueFrame {i j : Fin M.cover.size} (hij : i ≠ j) {q : X}
    (hi : q ∈ (M.cover.chart i).source) (hj : q ∈ (M.cover.chart j).source)
    (hp : M.cover.plateau i q ≠ 0)
    (hw : ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < M.radius) :
    M.changeMap i j M.base q (M.cover.patch (M.cover.frameChange M.centre) η i q) =
      M.cover.valueFrame (M.cover.frameChange M.centre) (M.valueStructure η) i j q := by
  have hE := M.cover.notMem_east hij (M.cover.mem_nbhd hi) (M.cover.mem_nbhd hj)
  refine ContinuousLinearMap.ext fun w => ?_
  rw [SourceCover.valueFrame_apply (M.isFrame hbd hv) hi, changeMap,
    M.lead_eq_valueStructure hv hi hE (M.cutoff_one i q hi (subset_tsupport _ hp)) hw]
  simp [hK.intertwine i j hij q ⟨⟨hi, hj⟩, hE⟩]

/-- A point under a chart where its plateau is one and another does not vanish is in the region of
the transfer to that chart, which takes it to the coordinate there. -/
private theorem mem_region_reading {l j : Fin M.cover.size} {x : ℝ × ℝ} (hxi : x ∈ interior strip)
    (hxt : toC x ∈ (M.cover.chart l).target)
    (hl : M.cover.plateau l (chartPoint (M.cover.chart l) x) = 1)
    (hj : M.cover.plateau j (chartPoint (M.cover.chart l) x) ≠ 0) :
    chartPoint (M.cover.chart l) x ∈ (M.cover.chart j).source ∧
      x ∈ (M.cover.reading hv (M.isFrame hbd hv) l j).region ∧
      holoMap (M.cover.chartChange l j) x =
        Complex.equivRealProdCLM ((M.cover.chart j).toFun (chartPoint (M.cover.chart l) x)) := by
  have hL := M.isFrame hbd hv
  set q := chartPoint (M.cover.chart l) x
  have hq : q ∈ (M.cover.chart l).source := (M.cover.chart l).map_target' hxt
  have hqj := M.cover.mem_source hq (M.cover.plateau_subset j (subset_tsupport _ hj))
  have hxq : Complex.equivRealProdCLM ((M.cover.chart l).toFun q) = x := by
    show Complex.equivRealProdCLM ((M.cover.chart l).toFun ((M.cover.chart l).invFun (toC x))) = x
    rw [(M.cover.chart l).right_inv' hxt, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨hqj, (M.cover.reading hv hL l j).mem_region hxi (subset_tsupport _ ?_), ?_⟩
  · rw [Function.mem_support, M.cover.transfer_mult hv hL _ _ l j (interior_subset hxi),
      chartField_of_mem _ _ hxt]
    show (M.cover.plateau l q * M.cover.plateau j q) • M.cover.frameChange M.centre l j q ≠ 0
    rw [hl, one_mul]
    refine fun h1 => ?_
    have h0 : M.cover.frameChange M.centre l j q = 0 := ContinuousLinearMap.ext fun w =>
      (smul_eq_zero.1 (DFunLike.congr_fun h1 w)).resolve_left hj
    have h := congrArg (fun T : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) => T (fun _ => 1) 0)
      (M.cover.frame_comp hL hqj hq hqj)
    simp [h0] at h
  · conv_lhs => rw [← hxq]
    exact M.cover.holoMap_chartChange hq hqj

variable (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈
    H.structuresSplitOver V) (h : IsSimpleCurve H Js g₁ g₂ ρs Pm Pp E u v) (hJp : J p₀ = Js)
  (hη : ∀ i, IsSmoothDecaying (CR.rep (η i)))
  {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ M.radius)
  (hchange : ∀ i j, ∀ q ∈ (M.cover.chart i).source ∩ (M.cover.chart j).source, q ∉ E →
    ∀ w : Fin 1 → ℂ, ‖w‖ < δ →
      M.point j q (M.cover.frameChange M.centre j i q w) = M.point i q w)
  (hsmall : ∀ l x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x‖ ≤ δ / 2)
  (hcurve : ∀ i, ∀ x ∈ M.weightPart i, M.point i (chartPoint (M.cover.chart i) x)
    (CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x) =
      u (chartPoint (M.cover.chart i) x))

include hv hbd hp' hδ hδr hsmall in
/-- The patched values where a cut-off function is not zero are small. -/
private theorem norm_patch_lt {i : Fin M.cover.size} {q : X} (hi : q ∈ (M.cover.chart i).source)
    (hψ : M.cover.psi i q ≠ 0) :
    ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < M.radius := by
  rw [← M.patch_eq_rep hv hp' (M.isFrame hbd hv) η hi (subset_tsupport _ hψ)]
  exact (hsmall i _).trans_lt (by linarith)

include hv hbd hp hp' hη hδ hδr hsmall in
/-- On its chart the derivative of the equation at a section with the jet of a test map is the
operator on that map. -/
private theorem ae_fderiv_jetExpr_test [FiniteDimensional ℝ P] (j : Fin M.cover.size) {Ω : Set ℂ}
    {ξ : ℂ → Fin 1 → ℂ} (hξ : ContDiff ℝ 1 ξ) (hξs : tsupport ξ ⊆ Ω)
    (f : continuousTests (Fin 1 → ℂ) Ω)
    (hf : ∀ z ∈ Ω, (f : ℂ → Fin 1 → ℂ) z = fderiv ℝ ξ z 1 +
      TR.linLead (M.lead j) (readAt (M.cover.reading hv (M.isFrame hbd hv)) j (M.base, η))
        (Complex.equivRealProdCLM z) (fderiv ℝ ξ z I) +
      M.operatorZero hv hbd η j (Complex.equivRealProdCLM z) (ξ z))
    {rs : TR.StripSections 1 p}
    (hrs : ∀ᵐ y ∂volume.restrict strip, y ∈ M.weightPart j → CR.jet rs y =
      (ξ (toC y), fderiv ℝ (fun x : ℝ × ℝ => ξ (toC x)) y (1, 0),
        fderiv ℝ (fun x : ℝ × ℝ => ξ (toC x)) y (0, 1))) :
    ∀ᵐ y ∂volume.restrict strip, y ∈ M.weightPart j →
      fderiv ℝ (TR.jetExpr (M.lead j) (M.zero j) y)
          (M.base, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η j) y)
          (0, CR.jet rs y) = (f : ℂ → Fin 1 → ℂ) (toC y) := by
  have hz := M.mem_domain_of_small hv hbd hδ hδr hsmall
  obtain ⟨hd1, hd2⟩ := M.readingDeriv_facts hv hbd hη hp' j
  obtain ⟨hJc, hAc, hb, -⟩ := (M.isSmoothStripCoeff j).linCoeff_props hp hp' (hz.2 j) hd1 hd2
  have hop := DFunLike.congr_fun (M.fderiv_stripMap_reading hv hbd hη hp hp' hz j) rs
  filter_upwards [(M.isSmoothStripCoeff j).fderiv_stripMap_ae hp hp' (hz.2 j)
      ((0 : P × M.data.Parameter), rs), TR.linOperator_ae_eq hJc hAc hb rs, hrs] with y h1 h2 h3 hy
  refine h1.symm.trans ((congrArg (fun F : Lp (Fin 1 → ℂ) p (volume.restrict strip) => F y)
    hop).trans (h2.trans ?_))
  rw [h3 hy]
  have hd : ∀ w, fderiv ℝ (fun x : ℝ × ℝ => ξ (toC x)) y w = fderiv ℝ ξ (toC y) (toC w) :=
    fun w => by
    rw [show (fun x : ℝ × ℝ => ξ (toC x)) = ξ ∘ toC from rfl,
      fderiv_comp y (hξ.differentiable one_ne_zero _)
        Complex.equivRealProdCLM.symm.differentiableAt, ContinuousLinearEquiv.fderiv]
    rfl
  by_cases hyΩ : toC y ∈ Ω
  · rw [hf _ hyΩ]
    simp only [hd]
    simp [operatorZero, Complex.equivRealProdCLM_symm_apply]
  · have hy' : toC y ∉ tsupport ξ := fun hh => hyΩ (hξs hh)
    simp only [hd]
    rw [image_eq_zero_of_notMem_tsupport (f := (f : ℂ → Fin 1 → ℂ)) fun hh => hyΩ (f.2.2.2 hh),
      image_eq_zero_of_notMem_tsupport hy', fderiv_of_notMem_tsupport ℝ hy']
    simp

include hv hbd hK hp hp' hJ h hJp hη hδ hδr hchange hsmall hcurve in
/-- The derivatives of the equations in a section change by the frames of values. -/
theorem ae_fderiv_change [FiniteDimensional ℝ P]
    (σ : Fin M.cover.size → TR.StripSections 1 p) (j l : Fin M.cover.size) (hlj : l ≠ j) :
    ∀ᵐ x ∂volume.restrict strip, toC x ∈ (M.cover.chart l).target →
      M.cover.psi l (chartPoint (M.cover.chart l) x) ≠ 0 →
      M.cover.psi j (chartPoint (M.cover.chart l) x) ≠ 0 →
      holoMap (M.cover.chartChange l j) x ∈ M.weightPart j →
      fderiv ℝ (TR.jetExpr (M.lead l) (M.zero l) x)
          (M.base, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x)
          (0, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p σ l) x) =
        M.cover.valueFrame (M.cover.frameChange M.centre) (M.valueStructure η) l j
          (chartPoint (M.cover.chart l) x)
          (fderiv ℝ (TR.jetExpr (M.lead j) (M.zero j) (holoMap (M.cover.chartChange l j) x))
            (M.base, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η j)
              (holoMap (M.cover.chartChange l j) x))
            (0, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p σ j)
              (holoMap (M.cover.chartChange l j) x))) := by
  have hzero := M.ae_jetExpr_eq_zero hJ h hJp (i := j)
    (ξ := combine (M.cover.reading hv (M.isFrame hbd hv)) p η j)
    ((M.cover.isSmoothDecaying_reading hv (M.isFrame hbd hv) hp' hη j).smooth.of_le (by simp))
    (fun x => (hsmall j x).trans_lt (by linarith)) (hcurve j)
  have hτ : (M.cover.reading hv (M.isFrame hbd hv) l j).map = M.cover.chartChange l j :=
    M.cover.transfer_map hv _ _ _ l j
  filter_upwards [M.fderiv_jetExpr_change hv hbd hp hp' hδ hδr hchange M.isOpen_domain.2
      M.data.eventually_regular.self_of_nhds
      (fun q hq => by rw [show M.base.2 = 0 from rfl, DeformationData.deform_zero]
                      exact hv.strip q hq)
      η σ 0 hsmall hlj,
    ae_of_ae (M.cover.reading hv (M.isFrame hbd hv) l j) hzero, ae_restrict_mem_interior]
    with x h7 h5 hxi hxt hψ hψj hTw
  rw [hτ] at h5
  have hl1 := (eventually_nhdsSet_iff_forall.1 (M.cover.plateau_one l) _
    (subset_tsupport _ hψ)).self_of_nhds
  have hj1 := (eventually_nhdsSet_iff_forall.1 (M.cover.plateau_one j) _
    (subset_tsupport _ hψj)).self_of_nhds
  obtain ⟨hqj, hr, -⟩ := M.mem_region_reading hv hbd hxi hxt hl1 (by rw [hj1]; exact one_ne_zero)
  have hql : chartPoint (M.cover.chart l) x ∈ (M.cover.chart l).source :=
    (M.cover.chart l).map_target' hxt
  rw [← M.changeMap_eq_valueFrame hv hbd hK hlj hql hqj (by rw [hl1]; exact one_ne_zero)
    (M.norm_patch_lt hv hbd hp' hδ hδr hsmall hql hψ)]
  exact h7 hxt hψ hψj (h5 hr hTw)

include hv hbd hK hp hp' hJ h hJp hη hδ hδr hchange hsmall hcurve in
/-- **The derivative on test sections.**  At the family of the curve the derivative of the glued
equation takes the section of a test map of a chart to the class of its image under the operator
of that chart. -/
theorem exists_fderiv_eq_test [FiniteDimensional ℝ P]
    (hL' : M.cover.IsFrame (M.cover.valueFrame (M.cover.frameChange M.centre) (M.valueStructure η)))
    (j : Fin M.cover.size) {Ω : Set ℂ}
    (hΩ : Ω ⊆ Complex.equivRealProdCLM ⁻¹' M.weightPart j) {ξ : ℂ → Fin 1 → ℂ}
    (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ) (hξs : tsupport ξ ⊆ Ω)
    (f : continuousTests (Fin 1 → ℂ) Ω)
    (hf : ∀ z ∈ Ω, (f : ℂ → Fin 1 → ℂ) z = fderiv ℝ ξ z 1 +
      TR.linLead (M.lead j) (readAt (M.cover.reading hv (M.isFrame hbd hv)) j (M.base, η))
        (Complex.equivRealProdCLM z) (fderiv ℝ ξ z I) +
      M.operatorZero hv hbd η j (Complex.equivRealProdCLM z) (ξ z)) :
    ∃ σ : (M.cover.system hv (M.isFrame hbd hv)).sections p,
      fderiv ℝ (gluedMap (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.gluing hv hL') M.lead
          M.zero) (M.base, η) (0, σ.1) =
        combineValue (M.cover.system hv hL').glue p (Pi.single j (testValue p Ω f)) := by
  have hgs : tsupport (fun x : ℝ × ℝ => ξ (toC x)) ⊆ M.weightPart j := fun y hy => by
    simpa using hΩ (hξs (tsupport_comp_subset_preimage ξ
      Complex.equivRealProdCLM.symm.continuous hy))
  obtain ⟨σ₀, hσ₀⟩ := TR.exists_testSection (p := p) hp'
    (hξ.comp Complex.equivRealProdCLM.symm.contDiff)
    (hξc.comp_homeomorph Complex.equivRealProdCLM.symm.toHomeomorph)
    fun y hy => by
      have hi : y ∈ interior (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := (hgs hy).1.1.1
      rwa [CR.interior_strip] at hi
  refine ⟨⟨combine (M.cover.system hv (M.isFrame hbd hv)).glue p (Pi.single j σ₀), ⟨_, rfl⟩⟩, ?_⟩
  have hz := M.mem_domain_of_small hv hbd hδ hδr hsmall
  rw [fderiv_gluedMap hp hp' (fun l => M.isSmoothStripCoeff l) M.isOpen_domain.1 hz]
  have hjets := M.ae_jet_reading_single hv hbd hp hp' j hgs hσ₀
  exact M.gluing_eq_test hv hbd (fun q hq => h.punctures.2.1 (.inr hq)) hp' hL'
    (D := fun l x => fderiv ℝ (TR.jetExpr (M.lead l) (M.zero l) x)
      (M.base, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x)
      (0, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p
        (combine (M.cover.system hv (M.isFrame hbd hv)).glue p (Pi.single j σ₀)) l) x))
    (fun l => (M.isSmoothStripCoeff l).fderiv_stripMap_ae hp hp' (hz.2 l) _) j hΩ f
    (M.ae_fderiv_jetExpr_test hv hbd hp hp' hη hδ hδr hsmall j hξ hξs f hf (hjets j).2)
    (fun l => (hjets l).1.mono fun x hx hxw hψj =>
      by rw [hx hxw hψj]; exact map_zero _)
    fun l hlj =>
      M.ae_fderiv_change hv hbd hK hp hp' hJ h hJp hη hδ hδr hchange hsmall hcurve _ j l hlj

include hv hbd hK hp hp' hJ h hJp hη hδ hδr hchange hsmall hcurve in
/-- The derivatives in a direction change by the frames of values. -/
private theorem ae_directionExpr_valueFrame (K : H.structuresSplitOver V) (hKp : K.1 = J p₀)
    (Y : DirectionOf H.1 V) (j l : Fin M.cover.size) (hlj : l ≠ j) :
    ∀ᵐ x ∂volume.restrict strip, toC x ∈ (M.cover.chart l).target →
      M.cover.psi l (chartPoint (M.cover.chart l) x) ≠ 0 →
      M.cover.psi j (chartPoint (M.cover.chart l) x) ≠ 0 →
      holoMap (M.cover.chartChange l j) x ∈ M.weightPart j →
      M.directionExpr Y K l x
          (0, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x) =
        M.cover.valueFrame (M.cover.frameChange M.centre) (M.valueStructure η) l j
          (chartPoint (M.cover.chart l) x)
          (M.directionExpr Y K j (holoMap (M.cover.chartChange l j) x)
            (0, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η j)
              (holoMap (M.cover.chartChange l j) x))) := by
  have hzero := M.ae_jetExpr_eq_zero hJ h hJp (i := j)
    (ξ := combine (M.cover.reading hv (M.isFrame hbd hv)) p η j)
    ((M.cover.isSmoothDecaying_reading hv (M.isFrame hbd hv) hp' hη j).smooth.of_le (by simp))
    (fun x => (hsmall j x).trans_lt (by linarith)) (hcurve j)
  have hτ : (M.cover.reading hv (M.isFrame hbd hv) l j).map = M.cover.chartChange l j :=
    M.cover.transfer_map hv _ _ _ l j
  filter_upwards [M.directionExpr_change hv hbd hp hp' hδ hδr hchange K hKp Y
      M.isOpen_params.2.2.2 M.data.eventually_regular.self_of_nhds
      (fun q hq => by rw [DeformationData.deform_zero]; exact hv.strip q hq)
      η hsmall hlj,
    ae_of_ae (M.cover.reading hv (M.isFrame hbd hv) l j) hzero, ae_restrict_mem_interior]
    with x h8 h5 hxi hxt hψ hψj hTw
  rw [hτ] at h5
  have hl1 := (eventually_nhdsSet_iff_forall.1 (M.cover.plateau_one l) _
    (subset_tsupport _ hψ)).self_of_nhds
  have hj1 := (eventually_nhdsSet_iff_forall.1 (M.cover.plateau_one j) _
    (subset_tsupport _ hψj)).self_of_nhds
  obtain ⟨hqj, hr, -⟩ := M.mem_region_reading hv hbd hxi hxt hl1 (by rw [hj1]; exact one_ne_zero)
  have hql : chartPoint (M.cover.chart l) x ∈ (M.cover.chart l).source :=
    (M.cover.chart l).map_target' hxt
  rw [← M.changeMap_eq_valueFrame hv hbd hK hlj hql hqj (by rw [hl1]; exact one_ne_zero)
    (M.norm_patch_lt hv hbd hp' hδ hδr hsmall hql hψ)]
  refine h8 hxt hψ hψj ?_
  have hh := h5 hr hTw
  rw [M.lead_eq_pathLead, M.zero_eq_pathZero] at hh
  rw [hKp]
  exact hh

include hv hbd hp' hJ h hη hδ hδr hsmall hcurve in
/-- Where a direction vanishes along the moving map so does the change of the equation, and
elsewhere it is the map whose image under the fibre derivative is the change of the equation of the
curve. -/
private theorem ae_directionExpr_facts (K : H.structuresSplitOver V) (hKp : K.1 = J p₀)
    (Y : DirectionOf H.1 V) (l : Fin M.cover.size) :
    let U := H.moving Pm Pp u v
    ∀ᵐ y ∂volume.restrict strip, y ∈ M.weightPart l →
      (Y.1 (v (chartPoint (M.cover.chart l) y)).re (U (chartPoint (M.cover.chart l) y)) = 0 →
        M.directionExpr Y K l y
          (0, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) y) = 0) ∧
      ∀ w : Fin 1 → ℂ,
        let q := chartPoint (M.cover.chart l) y
        let dI : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U ∘ (M.cover.chart l).invFun) (toC y) I
        fderiv ℝ (M.fibre l y)
            (CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) y) w =
          scalarEquiv.symm (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (M.cover.readingChart l) (u q)
            (H.twist.derivInv (v q) (u q) (Y.1 (v q).re (U q) (K.1 (v q).re (U q) dI) -
              K.1 (v q).re (U q) (Y.1 (v q).re (U q) dI))) : ℂ) →
        M.directionExpr Y K l y
          (0, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) y) = w := by
  intro U
  filter_upwards [M.ae_directionExpr_eq hJ h K hKp Y (i := l)
    (ξ := combine (M.cover.reading hv (M.isFrame hbd hv)) p η l)
    ((M.cover.isSmoothDecaying_reading hv (M.isFrame hbd hv) hp' hη l).smooth.of_le (by simp))
    (fun x => (hsmall l x).trans_lt (by linarith)) (hcurve l)] with y hy hyw
  obtain ⟨e, he⟩ := ((M.fibre_facts l).2 y hyw.1 _
    (mem_ball_zero_iff.2 ((hsmall l y).trans_lt (by linarith)))).1
  have hinj : Function.Injective (fderiv ℝ (M.fibre l y)
      (CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) y)) := he ▸ e.injective
  refine ⟨fun hY0 => (map_eq_zero_iff _ hinj).1 ((hy hyw).trans
    ((map_eq_zero_iff _ scalarEquiv.symm.injective).2 ?_)),
    fun w hw => hinj ((hy hyw).trans hw.symm)⟩
  rw [hY0]
  exact (congrArg _ ((congrArg _ (zero_commutator _ _)).trans (map_zero _))).trans (map_zero _)

include hv hbd hK hp hp' hJ h hJp hη hδ hδr hchange hsmall hcurve in
/-- **The derivative in a direction.**  At the family of the curve the derivative in a direction
that vanishes along the moving map off a part of a chart is the class of the test map that the
fibre derivative of that chart carries to the change of the equation. -/
theorem directionValue_eq_test
    (hL' : M.cover.IsFrame (M.cover.valueFrame (M.cover.frameChange M.centre) (M.valueStructure η)))
    (K : H.structuresSplitOver V) (hKp : K.1 = J p₀) (Y : DirectionOf H.1 V)
    (j : Fin M.cover.size) {Ω : Set ℂ} (hΩ : Ω ⊆ Complex.equivRealProdCLM ⁻¹' M.weightPart j)
    (hY : ∀ q ∉ Pm ∪ Pp, q ∉ (M.cover.chart j).invFun '' Ω →
      Y.1 (v q).re (H.moving Pm Pp u v q) = 0)
    (f : continuousTests (Fin 1 → ℂ) Ω)
    (hf : ∀ z ∈ Ω,
      let q := (M.cover.chart j).invFun z
      let U := H.moving Pm Pp u v
      let dI : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U ∘ (M.cover.chart j).invFun) z I
      fderiv ℝ (M.fibre j (Complex.equivRealProdCLM z))
          (CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η j)
            (Complex.equivRealProdCLM z)) ((f : ℂ → Fin 1 → ℂ) z) =
        scalarEquiv.symm (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (M.cover.readingChart j) (u q)
          (H.twist.derivInv (v q) (u q) (Y.1 (v q).re (U q) (K.1 (v q).re (U q) dI) -
            K.1 (v q).re (U q) (Y.1 (v q).re (U q) dI))) : ℂ)) :
    M.directionValue (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.gluing hv hL') Y K
        ((0 : M.data.Parameter), η) =
      combineValue (M.cover.system hv hL').glue p (Pi.single j (testValue p Ω f)) := by
  have hdom : ((0 : M.data.Parameter), η) ∈
      gluedDomain (M.cover.reading hv (M.isFrame hbd hv)) M.params fun _ => M.radius :=
    mem_gluedDomain_of_bound M.isOpen_params.2.2.2 (c := fun _ => δ / 2) (fun _ => by linarith)
      hsmall
  rw [directionValue, gluedMap_sub]
  have hfacts := M.ae_directionExpr_facts hv hbd hp' hJ h hη hδ hδr hsmall hcurve K hKp Y
  refine M.gluing_eq_test hv hbd (fun q hq => h.punctures.2.1 (.inr hq)) hp' hL'
    (D := fun l y => M.directionExpr Y K l y
      (0, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) y))
    (fun l => ?_) j hΩ f ((hfacts j).mono fun y hy hyw => ?_)
    (fun l => (hfacts l).mono fun x hx hxw hψj => (hx hxw).1 (hY _ ?_ ?_))
    fun l hlj => M.ae_directionExpr_valueFrame hv hbd hK hp hp' hJ h hJp hη hδ hδr hchange hsmall
      hcurve K hKp Y j l hlj
  · exact (Lp.coeFn_sub _ _).trans (((M.isSmoothStripCoeff_path
      (fun x₀ => contDiffOn_commutatorPath x₀ (contDiffOn_coefficients_structure K x₀) (Y.2.1 x₀))
      l).stripMap_ae hp hp' (hdom.2 l)).sub
        ((M.isSmoothStripCoeff_path (contDiffOn_coefficients_structure K) l).stripMap_ae hp hp'
          (hdom.2 l)))
  · by_cases hyΩ : toC y ∈ Ω
    · refine (hy hyw).2 _ ?_
      have h3 := hf _ hyΩ
      simp only [ContinuousLinearEquiv.apply_symm_apply] at h3
      exact h3
    · rw [image_eq_zero_of_notMem_tsupport (f := (f : ℂ → Fin 1 → ℂ)) fun hh => hyΩ (f.2.2.2 hh)]
      obtain ⟨hys, hq, -⟩ := M.of_mem_offEast hyw.1
      refine (hy hyw).1 (hY _ (disjoint_left.1 (M.cover.disjoint_source j) hq) ?_)
      rintro ⟨z, hz, he⟩
      refine hyΩ ((M.cover.chart j).symm.injOn ?_ (M.mem_target hys) he ▸ hz)
      have hzt := M.mem_target (M.of_mem_offEast (hΩ hz).1).1
      rwa [show toC (Complex.equivRealProdCLM z) = z from
        ContinuousLinearEquiv.symm_apply_apply _ _] at hzt
  · exact disjoint_left.1 (M.cover.disjoint_source l) (M.of_mem_offEast hxw.1).2.1
  · rintro ⟨z, hz, he⟩
    refine (hΩ hz).2 (Eq.trans (congrArg _ ?_) hψj)
    rw [chartPoint, show toC (Complex.equivRealProdCLM z) = z from
      ContinuousLinearEquiv.symm_apply_apply _ _]
    exact he

end CurveModel

end BorderedFloer.Isotopy
