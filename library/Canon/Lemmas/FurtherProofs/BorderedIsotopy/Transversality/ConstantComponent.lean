/-
The cokernel of a model near a twisted curve over a component on which the curve is constant.
-/
import Canon.Lemmas.BorderedFloer.Strips.Transversality.ConstantComponent
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.ModelFibre
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Transversality.ModelTests

/-!
# The cokernel along a constant component of a twisted curve

Where the surface projection of a twisted curve takes a value off the support of the twist, the
equation of the model is, near the jets of the curve, that of an untwisted one.  So over a part on
which the projection is constant with such a value the derivative on the sections of maps of the
strip is the known one, and a functional that kills the derivative on sections kills the test maps
over the part.

## Main results

* `BorderedFloer.Isotopy.CurveModel.jetExpr_eventuallyEq`: the equation off the support.
* `BorderedFloer.Isotopy.CurveModel.ae_fderiv_component`: the derivative on these sections.
* `BorderedFloer.Isotopy.CurveModel.eq_zero_of_constant_part`: the functional vanishes.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover
open StableMappingClass.Moduli BorderedRiemannSurface

open private exists_indicator norm_le_of_eLpNorm_le sub_ae_indicator add_ae_indicator
  indicator_ae_congr indicator_diff_eq mul_div_succ_le abs_le_of_split jet_off_part
  exists_component_preimage exists_component_bound from
  Canon.Lemmas.BorderedFloer.Strips.Transversality.ConstantComponent

noncomputable section

namespace BorderedFloer.Isotopy

open Strips Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

namespace CurveModel

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {V : Set H.Surface}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)

/-- At values off the support of the twist the coefficients are those of an untwisted curve. -/
theorem coeff_of_notMem_support {l : Fin M.cover.size} {x : ℝ × ℝ}
    (hx : x ∈ strip ∩ chartPart (M.cover.chart l)) {w : Fin 1 → ℂ} (hw : w ∈ ball 0 M.radius)
    (ha : (M.cover.readingChart l).symm (scalarEquiv (M.fibre l x w)) ∉ H.twist.support)
    (c : P × M.data.Parameter) :
    M.lead l x (c, w) = M.toCurveModel.lead l x (c, w) ∧
      M.zero l x (c, w) = M.toCurveModel.zero l x (c, w) := by
  by_cases hl : Disjoint (M.cover.nbhd l) E
  swap
  · simp only [lead, zero, Strips.CurveModel.lead, Strips.CurveModel.zero, if_neg hl, and_self]
  rw [M.fibre_flat hl hx (mem_ball_zero_iff.1 hw)] at ha
  have hlead : ∀ q : P × M.data.Parameter,
      equationLead (M.cover.readingChart l) J (chartModel M.data M.disc M.scale l) x
          (q, fibreChart (M.expMap l) (M.map l) x w) =
        Strips.equationLead (M.cover.readingChart l) J (chartModel M.data M.disc M.scale l) x
          (q, fibreChart (M.expMap l) (M.map l) x w) := fun q => twistedCoeff_of_notMem ha
  have hterm : equationTerm (M.cover.readingChart l) J (chartModel M.data M.disc M.scale l) x
      (c, fibreChart (M.expMap l) (M.map l) x w) = 0 := twistedTerm_of_notMem ha
  simp only [lead, zero, Strips.CurveModel.lead, Strips.CurveModel.zero, if_pos hl, chartLead,
    chartZero, Strips.chartLead, Strips.chartZero, extendLead, extendZero, pulledZero,
    Pi.add_apply, pullLead, pullZero, pullTerm, hlead, hterm, map_zero, add_zero, and_self]

/-- Near a jet whose value lies off the support of the twist the equation is that of an untwisted
curve. -/
theorem jetExpr_eventuallyEq {l : Fin M.cover.size} {x : ℝ × ℝ} (hx : x ∈ M.offEast l)
    {j : TR.Jet 1} (hj : j.1 ∈ ball (0 : Fin 1 → ℂ) M.radius)
    (ha : M.point l (chartPoint (M.cover.chart l) x) j.1 ∉ H.twist.support)
    (c : P × M.data.Parameter) :
    TR.jetExpr (M.lead l) (M.zero l) x =ᶠ[𝓝 (c, j)]
      TR.jetExpr (M.toCurveModel.lead l) (M.toCurveModel.zero l) x := by
  obtain ⟨hxs, hq, -⟩ := M.of_mem_offEast hx
  have hbs := isOpen_ball.mem_nhds hj
  have hpt : ∀ w ∈ ball (0 : Fin 1 → ℂ) M.radius,
      (M.cover.readingChart l).symm (scalarEquiv (M.fibre l x w)) =
        M.point l (chartPoint (M.cover.chart l) x) w := fun w hw => by
    rw [M.scalarEquiv_fibre, (M.cover.readingChart l).left_inv
      (M.point_mem hq (mem_ball_zero_iff.1 hw))]
  have hcont : ContinuousAt (fun w => (M.cover.readingChart l).symm
      (scalarEquiv (M.fibre l x w))) j.1 := by
    have hf : ContinuousAt (fun w => M.fibre l x w) j.1 :=
      ((M.fibre_facts l).1.continuousOn.comp (f := fun w : Fin 1 → ℂ => (x, w))
        (continuous_const.prodMk continuous_id).continuousOn fun w hw => ⟨hx, hw⟩).continuousAt hbs
    exact ((M.cover.readingChart l).continuousAt_symm ((M.fibre_facts l).2 x hx _ hj).2).comp
      (f := fun w => scalarEquiv (M.fibre l x w)) (scalarEquiv.continuous.continuousAt.comp hf)
  have hev : ∀ᶠ w in 𝓝 j.1, w ∈ ball (0 : Fin 1 → ℂ) M.radius ∧
      (M.cover.readingChart l).symm (scalarEquiv (M.fibre l x w)) ∉ H.twist.support :=
    (eventually_mem_set.2 hbs).and (hcont.eventually
      (H.twist.isClosed_support.isOpen_compl.mem_nhds fun hh => ha (hpt _ hj ▸ hh)))
  have hproj : ContinuousAt (fun q : (P × M.data.Parameter) × TR.Jet 1 => q.2.1) (c, j) :=
    (continuous_fst.comp continuous_snd).continuousAt
  filter_upwards [hproj.eventually hev] with q hq
  obtain ⟨h1, h2⟩ := M.coeff_of_notMem_support hxs hq.1 hq.2 q.1
  simp only [TR.jetExpr, h1, h2]

variable [BorderedRiemannSurface X] [CompactSpace X] {S : Set X} {a : H.Surface}
  {b : OpenPartialHomeomorph H.Surface ℂ}
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {η : Fin M.cover.size → TR.StripSections 1 p}
  (hS : IsClopen S) (hSv : BijOn v (S \ (Pm ∪ Pp)) closedStrip)
  (hu : EqOn u (fun _ => a) S) (hαa : a ∈ H.alphaSet) (hβa : a ∈ H.betaSet)
  (haT : a ∉ H.twist.support)
  (hb : IsFlatChart H.1 b) (hab : a ∈ b.source)
  (hη : ∀ i, IsSmoothDecaying (CR.rep (η i))) (hp : 2 < p) (hp' : p ≠ ⊤)
  {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ M.radius)
  (hsmall : ∀ l x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x‖ ≤ δ / 2)
  (hchange : ∀ i j, ∀ q ∈ (M.cover.chart i).source ∩ (M.cover.chart j).source, q ∉ E →
    ∀ w : Fin 1 → ℂ, ‖w‖ < δ →
      M.point j q (M.cover.frameChange M.centre j i q w) = M.point i q w)
  (hcurve : ∀ i, ∀ x ∈ M.weightPart i, M.point i (chartPoint (M.cover.chart i) x)
    (CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x) =
      u (chartPoint (M.cover.chart i) x))
  (hSE : Disjoint S E) (hEb : E ⊆ (𝓡∂ 2).boundary X)

include hu hS hSv hβa haT hb hab hη hp' hδ hδr hsmall hcurve hSE hEb in
/-- **The derivative on the sections of maps of the strip.** -/
theorem ae_fderiv_component [FiniteDimensional ℝ P] (K : H.structuresSplitOver V)
    (hKp : K.1 = J p₀) {w : ℝ × ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    {σ : (M.cover.system hv (M.isFrame hbd hv)).sections p}
    (hσ : ∀ l, ContDiffOn ℝ ∞
        (CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p σ.1 l)) strip ∧
      ∀ x ∈ M.weightPart l,
        CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p σ.1 l) x =
          (M.componentDomain S l).indicator
            (fun x => M.componentFrame hv hbd η b a l x (w (M.componentCoord l x))) x)
    (l : Fin M.cover.size) :
    ∀ᵐ x ∂volume.restrict strip, x ∈ M.weightPart l →
      fderiv ℝ (TR.jetExpr (M.lead l) (M.zero l) x)
          (M.base, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x)
          (0, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p σ.1 l) x) =
        (M.componentDomain S l).indicator (fun x => M.componentOperator a b hv hbd η K.1 l x
          (fderiv ℝ w (M.componentCoord l x) (1, 0) +
            pointStructure K.1 b a (M.componentCoord l x).1
              (fderiv ℝ w (M.componentCoord l x) (0, 1)))) x := by
  have hξs := (M.cover.isSmoothDecaying_reading hv (M.isFrame hbd hv) hp' hη l).smooth
  filter_upwards [M.toCurveModel.ae_fderiv_component hv hbd hS hSv hu hβa hb hab hη hp' hδ hδr
      hsmall hcurve hSE hEb K hKp hw hσ l,
    TR.jet_ae_eq_fderiv ((hξs.of_le (by simp)).mono TR.openStrip_subset_strip),
    TR.jet_ae_eq_fderiv (((hσ l).1.of_le (by simp)).mono TR.openStrip_subset_strip)]
    with x hstat hjη hjσ hx
  by_cases hxS : chartPoint (M.cover.chart l) x ∈ S
  · rw [← hstat hx, (M.jetExpr_eventuallyEq hx.1 ?_ ?_ _).fderiv_eq]
    · rw [hjη]
      exact M.reading_mem_ball hv hbd hδ hδr hsmall l x
    · rw [hjη]
      have hx₀ : M.point l (chartPoint (M.cover.chart l) x) _ = a := (hcurve l x hx).trans (hu hxS)
      exact fun hh => haT (hx₀ ▸ hh)
  · rw [hjσ]
    refine (jet_off_part M.toCurveModel hS _ (hσ l).2 hx hxS).trans ?_
    rw [indicator_of_notMem fun h => hxS h.2, indicator_of_notMem fun h => hxS h.2]

variable {Js : H.StructureFamily} {g₁ g₂ : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (hK : M.cover.IsFibreStructure (M.cover.frameChange M.centre) (M.valueStructure η))
  (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
  (h : IsSimpleCurve H Js g₁ g₂ ρs Pm Pp E u v) (hJp : J p₀ = Js)
  (hL' : M.cover.IsFrame (M.cover.valueFrame (M.cover.frameChange M.centre) (M.valueStructure η)))

include hEb hK hJ h hJp hp hp' hη hδ hδr hsmall hchange hcurve in
/-- Classes cut off where the cut-off function of a chart is not zero glue to the class of that of
the chart. -/
private theorem glue_cutoff [FiniteDimensional ℝ P] (j : Fin M.cover.size)
    {σ : Fin M.cover.size → TR.StripSections 1 p}
    {e e' : Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)}
    (he : ∀ l, e l =ᵐ[volume.restrict strip] fun x =>
      fderiv ℝ (TR.jetExpr (M.lead l) (M.zero l) x)
        (M.base, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x)
        (0, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p σ l) x))
    (he' : ∀ l, e' l =ᵐ[volume.restrict strip] (M.weightPart l ∩
      chartPoint (M.cover.chart l) ⁻¹' {q | M.cover.psi j q ≠ 0}).indicator (e l))
    {F : Lp (Fin 1 → ℂ) p (volume.restrict strip)}
    (hF : F =ᵐ[volume.restrict strip] (M.weightPart j).indicator (e j)) :
    combineValue (M.cover.gluing hv hL') p e' =
      combineValue (M.cover.system hv hL').glue p (Pi.single j F) := by
  refine M.gluing_eq_single hv hbd hEb hp' hL' (fun l => (he' l).trans (indicator_ae_congr (he l)))
    j F ?_ ?_ (fun l => ?_) fun l hlj => ?_
  · filter_upwards [hF] with y hy hyw
    rw [hy, indicator_of_notMem hyw]
  · filter_upwards [hF, he j] with y hy hy' hyw
    rw [hy, indicator_of_mem hyw, indicator_of_mem (show y ∈ M.weightPart j ∩
      chartPoint (M.cover.chart j) ⁻¹' {q | M.cover.psi j q ≠ 0} from ⟨hyw, hyw.2⟩), hy']
  · exact Eventually.of_forall fun x _ hψ => indicator_of_notMem (fun hh => hh.2 hψ) _
  · filter_upwards [M.ae_fderiv_change hv hbd hK hp hp' hJ h hJp hη hδ hδr hchange hsmall hcurve
      σ j l hlj, ae_restrict_mem_interior] with x hx hxi hxt hψ hψj hTw
    rw [indicator_of_mem (show x ∈ M.weightPart l ∩
        chartPoint (M.cover.chart l) ⁻¹' {q | M.cover.psi j q ≠ 0} from
          ⟨M.mem_weightPart hEb hxi hxt hψ, hψj⟩),
      indicator_of_mem (show holoMap (M.cover.chartChange l j) x ∈ M.weightPart j ∩
        chartPoint (M.cover.chart j) ⁻¹' {q | M.cover.psi j q ≠ 0} from ⟨hTw, hTw.2⟩)]
    exact hx hxt hψ hψj hTw

include hEb hK hJ h hJp hp hp' hη hδ hδr hsmall hchange hcurve in
/-- **Values near those of a test map.**  If the derivatives on a section are over the part a
factor of a function and zero elsewhere, and off the part where the cut-off function of one chart
is not zero that factor and on it the difference to a test map are small, then the class of the
test map differs from the glued derivative by little. -/
private theorem glue_single_le [FiniteDimensional ℝ P]
    (Λ : (Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)) →L[ℝ] ℝ)
    {σ : Fin M.cover.size → TR.StripSections 1 p}
    (h0 : Λ (fderiv ℝ (gluedMap (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.gluing hv hL')
      M.lead M.zero) (M.base, η) (0, σ)) = 0)
    {N : Fin M.cover.size → ℝ × ℝ → Fin 1 → ℂ}
    (hN : ∀ l, ∀ᵐ x ∂volume.restrict strip, x ∈ M.weightPart l →
      fderiv ℝ (TR.jetExpr (M.lead l) (M.zero l) x)
          (M.base, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x)
          (0, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p σ l) x) = N l x)
    (j : Fin M.cover.size) {Ω : Set ℂ}
    (hΩ : Ω ⊆ Complex.equivRealProdCLM ⁻¹' M.weightPart j) (f : continuousTests (Fin 1 → ℂ) Ω)
    {c : ℝ} (hc : 0 ≤ c)
    (hoff : ∀ l, eLpNorm ((M.weightPart l ∩ {x | M.cover.psi j
      (chartPoint (M.cover.chart l) x) = 0}).indicator (N l)) p (volume.restrict strip) ≤
      ENNReal.ofReal c)
    (hon : eLpNorm ((M.weightPart j).indicator fun x => N j x - (f : ℂ → Fin 1 → ℂ) (toC x)) p
      (volume.restrict strip) ≤ ENNReal.ofReal c) :
    |Λ (combineValue (M.cover.system hv hL').glue p (Pi.single j (testValue p Ω f)))| ≤
      (‖Λ.comp ((combineValue (M.cover.system hv hL').glue p).comp (ContinuousLinearMap.single ℝ
          (fun _ : Fin M.cover.size => Lp (Fin 1 → ℂ) p (volume.restrict strip)) j))‖ +
        ‖Λ.comp (combineValue (M.cover.gluing hv hL') p)‖) * c := by
  have hz := M.mem_domain_of_small hv hbd hδ hδr hsmall
  have h1 := (congrArg Λ (fderiv_gluedMap hp hp' (r := M.cover.reading hv (M.isFrame hbd hv))
    (G := M.cover.gluing hv hL') (fun l => M.isSmoothStripCoeff l) M.isOpen_domain.1 hz
    ((0 : P × M.data.Parameter), σ))).symm.trans h0
  let A : Fin M.cover.size → Set (ℝ × ℝ) := fun l =>
    M.weightPart l ∩ chartPoint (M.cover.chart l) ⁻¹' {q | M.cover.psi j q ≠ 0}
  have hA : ∀ l, IsOpen (A l) := fun l =>
    ((M.cover.chart l).continuousOn_invFun.comp
      Complex.equivRealProdCLM.symm.continuous.continuousOn fun _ hy =>
        M.mem_target (M.of_mem_offEast hy.1).1).isOpen_inter_preimage (M.isOpen_weightPart l)
      (isOpen_ne_fun (M.cover.psi j).contMDiff.continuous continuous_const)
  have he := fun l => (M.isSmoothStripCoeff l).fderiv_stripMap_ae hp hp' (hz.2 l)
    (readAt (M.cover.reading hv (M.isFrame hbd hv)) l ((0 : P × M.data.Parameter), σ))
  choose e' he' using fun l => exists_indicator (fderiv ℝ (TR.stripMap (M.lead l) (M.zero l))
      (readAt (M.cover.reading hv (M.isFrame hbd hv)) l (M.base, η))
      (readAt (M.cover.reading hv (M.isFrame hbd hv)) l ((0 : P × M.data.Parameter), σ)))
    (hA l).measurableSet
  choose E' hE' using fun l => exists_indicator (fderiv ℝ (TR.stripMap (M.lead l) (M.zero l))
      (readAt (M.cover.reading hv (M.isFrame hbd hv)) l (M.base, η))
      (readAt (M.cover.reading hv (M.isFrame hbd hv)) l ((0 : P × M.data.Parameter), σ)))
    ((M.isOpen_weightPart l).measurableSet.diff (hA l).measurableSet)
  obtain ⟨F, hF⟩ := exists_indicator (fderiv ℝ (TR.stripMap (M.lead j) (M.zero j))
      (readAt (M.cover.reading hv (M.isFrame hbd hv)) j (M.base, η))
      (readAt (M.cover.reading hv (M.isFrame hbd hv)) j ((0 : P × M.data.Parameter), σ)))
    (M.isOpen_weightPart j).measurableSet
  have hsplit := M.cover.gluing_congr hv hL' hp' (e' := e' + E') fun l => by
    filter_upwards [add_ae_indicator (he' l) (hE' l), ae_restrict_mem_interior]
      with x hx hxi hxt hψ
    exact hx (M.mem_weightPart hEb hxi hxt hψ)
  have hglue := M.glue_cutoff hv hbd hη hp hp' hδ hδr hsmall hchange hcurve hEb hK hJ h hJp hL'
    j he he' hF
  refine abs_le_of_split (Λ.comp (combineValue (M.cover.gluing hv hL') p))
    (Λ.comp ((combineValue (M.cover.system hv hL').glue p).comp (ContinuousLinearMap.single ℝ
      (fun _ : Fin M.cover.size => Lp (Fin 1 → ℂ) p (volume.restrict strip)) j)))
    (e' := e') (E := E') ((congrArg Λ hsplit).symm.trans h1) (congrArg Λ hglue) hc (fun l => ?_) ?_
  · refine norm_le_of_eLpNorm_le ?_ hc (hoff l)
    filter_upwards [hE' l, he l, hN l] with x h1 h2 h3
    exact h1.trans (indicator_diff_eq (by simp) (fun hxw => h2.trans (h3 hxw)))
  · refine norm_le_of_eLpNorm_le (sub_ae_indicator hF (coeFn_testValue f) ?_ ?_) hc hon
    · exact Eventually.of_forall fun x hx =>
        image_eq_zero_of_notMem_tsupport fun hh => hx (by simpa using hΩ (f.2.2.2 hh))
    · filter_upwards [he j, hN j] with x h2 h3 hxw
      exact h2.trans (h3 hxw)

include hS hSv hu hαa hβa haT hb hab hK hJ h hJp hp hp' hη hδ hδr hsmall hchange hcurve hSE hEb in
/-- **Parts on which the curve is constant.**  A functional that kills the derivative of the glued
equation in the sections kills the test maps over a part that covers the strip once on which the
surface projection is constant, with a value off the support of the twist. -/
theorem eq_zero_of_constant_part [FiniteDimensional ℝ P] (K : H.structuresSplitOver V)
    (hKp : K.1 = J p₀) (hdet : 0 ≤ CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) b a))
    (Λ : (Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)) →L[ℝ] ℝ)
    (hΛσ : ∀ σ : (M.cover.system hv (M.isFrame hbd hv)).sections p,
      Λ (fderiv ℝ (gluedMap (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.gluing hv hL') M.lead
        M.zero) (M.base, η) (0, σ.1)) = 0)
    (j : Fin M.cover.size) {Ω : Set ℂ}
    (hΩ : Ω ⊆ Complex.equivRealProdCLM ⁻¹' M.weightPart j)
    (hΩS : Ω ⊆ (M.cover.chart j).invFun ⁻¹' S) (f : continuousTests (Fin 1 → ℂ) Ω) :
    Λ (combineValue (M.cover.system hv hL').glue p (Pi.single j (testValue p Ω f))) = 0 := by
  obtain ⟨hJs, hJsq, hJpos⟩ := pointStructure_facts K hb hab hdet
  obtain ⟨g, hgc, hgs, hg0, hgf⟩ := exists_component_preimage M.toCurveModel hv hbd hS hSv hu hβa
    hb hab hη hp' hδ hδr hsmall hSE K j hΩ hΩS f
  obtain ⟨C, hC0, hC⟩ := exists_component_bound M.toCurveModel hv hbd hS hSv hu hβa hb hab hη hp' hδ
    hδr hsmall K
  let T := Λ.comp ((combineValue (M.cover.system hv hL').glue p).comp (ContinuousLinearMap.single ℝ
    (fun _ : Fin M.cover.size => Lp (Fin 1 → ℂ) p (volume.restrict strip)) j))
  let G := Λ.comp (combineValue (M.cover.gluing hv hL') p)
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => le_trans ?_ (zero_add ε).ge)
  let ε' := ε / ((‖T‖ + ‖G‖) * C + 1)
  have hε' : 0 < ε' := by positivity
  obtain ⟨w, hw, hwc, hwb, hR⟩ := exists_approx_constantStrip hJs hJsq hJpos hp hp'
    ((hgc.memLp_of_hasCompactSupport hgs).restrict strip) hε'
  obtain ⟨σ, hσ⟩ := M.exists_section_component hv hS hSv hu hαa hβa hb hab hbd hη hp hp' hδ hδr
    hsmall hchange hcurve hSE hEb hw hwc hwb
  have hD := M.ae_fderiv_component hv hbd hS hSv hu hβa haT hb hab hη hp' hδ hδr hsmall hcurve hSE
    hEb K hKp hw hσ
  let R : ℝ × ℝ → ℂ := fun x =>
    fderiv ℝ w x (1, 0) + pointStructure K.1 b a x.1 (fderiv ℝ w x (0, 1)) - g x
  have hRm : AEStronglyMeasurable R (volume.restrict strip) := by
    refine ContinuousOn.aestronglyMeasurable ?_ CR.measurableSet_strip
    have h1 := (hw.continuous_fderiv (by simp))
    exact ((h1.clm_apply continuous_const).continuousOn.add ((hJs.continuousOn.comp
      continuous_fst.continuousOn fun x hx => hx.1).clm_apply
        (h1.clm_apply continuous_const).continuousOn)).sub hgc.continuousOn
  have hbound : ∀ l (φ : ℝ × ℝ → Fin 1 → ℂ), (∀ᵐ x ∂volume.restrict strip, ‖φ x‖ ≤
      ‖(M.weightPart l ∩ chartPoint (M.cover.chart l) ⁻¹' S).indicator
        (fun x => M.componentOperator a b hv hbd η K.1 l x (R (M.componentCoord l x))) x‖) →
      eLpNorm φ p (volume.restrict strip) ≤ ENNReal.ofReal (C * ε') := fun l φ hφ => by
    refine (hC l R hRm φ hφ).trans ?_
    rw [ENNReal.ofReal_mul hC0]
    gcongr
  refine (M.glue_single_le hv hbd hη hp hp' hδ hδr hsmall hchange hcurve hEb hK hJ h hJp hL'
    Λ (hΛσ σ) hD j hΩ f (mul_nonneg hC0 hε'.le) (fun l => hbound l _ ?_) (hbound j _ ?_)).trans ?_
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ M.weightPart l ∧ M.cover.psi j (chartPoint (M.cover.chart l) x) = 0
    swap
    · rw [indicator_of_notMem (by exact hx), norm_zero]
      exact norm_nonneg _
    rw [indicator_of_mem (show x ∈ M.weightPart l ∩ _ from hx)]
    by_cases hxS : chartPoint (M.cover.chart l) x ∈ S
    · rw [indicator_of_mem (show x ∈ M.componentDomain S l from
        ⟨(M.of_mem_offEast hx.1.1).1, hxS⟩), indicator_of_mem
        (show x ∈ M.weightPart l ∩ _ from ⟨hx.1, hxS⟩)]
      simp only [R, hg0 l x ⟨hx.1, hxS⟩ hx.2, sub_zero]
      exact le_rfl
    · rw [indicator_of_notMem fun hh => hxS hh.2, norm_zero]
      exact norm_nonneg _
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ M.weightPart j
    swap
    · rw [indicator_of_notMem hx, norm_zero]
      exact norm_nonneg _
    rw [indicator_of_mem hx]
    by_cases hxS : chartPoint (M.cover.chart j) x ∈ S
    · rw [indicator_of_mem (show x ∈ M.componentDomain S j from
        ⟨(M.of_mem_offEast hx.1).1, hxS⟩), indicator_of_mem
        (show x ∈ M.weightPart j ∩ _ from ⟨hx, hxS⟩), ← hgf x ⟨hx, hxS⟩, ← map_sub]
    · rw [indicator_of_notMem fun hh => hxS hh.2, image_eq_zero_of_notMem_tsupport
        (f := (f : ℂ → Fin 1 → ℂ)) fun hh => hxS (hΩS (f.2.2.2 hh)), sub_zero, norm_zero]
      exact norm_nonneg _
  · exact mul_div_succ_le (add_nonneg (norm_nonneg T) (norm_nonneg G)) hC0 hε.le

end CurveModel

end BorderedFloer.Isotopy
