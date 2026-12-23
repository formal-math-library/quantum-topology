/-
A field of the surface in the charts of a twisted model.
-/
import Canon.Lemmas.BorderedFloer.Strips.Index.AngularValue
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Index.ModelBranched

/-!
# Fields along the centre of a model

A field of the surface gives at the centre of a model a vector in every chart.  In the complex
coordinates of the structure of the fibre, times a factor of absolute value one that is continuous
off east infinity and undoes there the turn of an angular field, these vectors form the values of a
field of the line, continuous up to the punctures at east infinity, where it is one.

## Main definitions

* `BorderedFloer.Isotopy.CurveModel.fieldValue`: the values.
* `BorderedFloer.Isotopy.CurveModel.fieldMap`: the linear maps from the components to the values.

## Main results

* `BorderedFloer.Isotopy.CurveModel.fieldValue_eq`: the values change by the factors.
* `BorderedFloer.Isotopy.CurveModel.continuousOn_fieldValue`: continuity.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer SymmetricProductSpace FloerAnalysis StripCover
open FloerAnalysis.TransverseField (component IsContinuousField)
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

namespace CurveModel

open Strips.CurveModel (centre_mem contMDiffOn_chart fieldVector_eq fieldVector_eq_zero_iff
  frameChange_fieldVector)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) (F : H.Surface → ℂ) (ϑ : X → ℝ)

open scoped Classical in
/-- The value of the field in the complex coordinates of a chart, turned by `ϑ`, and one at east
infinity. -/
def fieldValue (i : Fin M.cover.size) (z : ℂ) : ℂ :=
  if (M.cover.chart i).invFun z ∈ E then 1 else
    Complex.exp (ϑ ((M.cover.chart i).invFun z) * Complex.I) *
      Index.lineCoord (M.rawLead i (equivRealProdCLM z) (M.base, 0))
        (M.fieldVector F i ((M.cover.chart i).invFun z))

/-- The linear map that takes the component at the centre in the chart `φ` of the surface to the
value in a chart. -/
def fieldMap (i : Fin M.cover.size) (φ : OpenPartialHomeomorph H.Surface ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  let q := (M.cover.chart i).invFun z
  Complex.exp (ϑ q * Complex.I) •
    ((Index.lineCoordMap (M.rawLead i (equivRealProdCLM z) (M.base, 0) (fun _ => 1) 0)).comp
      ((M.cover.readingFactor M.centre i q)⁻¹ •
        fderiv ℝ (M.cover.readingChart i ∘ φ.symm) (φ (M.centre q))))

variable {M F ϑ}

/-- The value at the coordinate of a point. -/
theorem fieldValue_coord {i : Fin M.cover.size} {q : X} (hq : q ∈ (M.cover.chart i).source)
    (hE : q ∉ E) :
    M.fieldValue F ϑ i ((M.cover.chart i).toFun q) = Complex.exp (ϑ q * Complex.I) *
      Index.lineCoord (M.rawLead i (equivRealProdCLM ((M.cover.chart i).toFun q)) (M.base, 0))
        (M.fieldVector F i q) := by
  rw [fieldValue, (M.cover.chart i).left_inv' hq, if_neg hE]

/-- **The values vanish with the field** off east infinity, where they are one. -/
theorem fieldValue_eq_zero_iff {i : Fin M.cover.size} {q : X}
    (hq : q ∈ (M.cover.chart i).source) :
    M.fieldValue F ϑ i ((M.cover.chart i).toFun q) = 0 ↔ q ∉ E ∧ F (M.centre q) = 0 := by
  by_cases hE : q ∈ E
  · simp [fieldValue, (M.cover.chart i).left_inv' hq, hE]
  · have hpos := (M.rawLead_facts (M.coord_mem hq) (mem_ball_self M.radius_pos)).2
    rw [fieldValue_coord hq hE, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _),
      ← fieldVector_eq_zero_iff (F := F) hq hE, and_iff_right hE]
    refine ⟨fun h => ?_, fun h => by simp [h, Index.lineCoord]⟩
    have := Index.lineFrame_lineCoord hpos (M.fieldVector F i q)
    rwa [h, map_zero, eq_comm] at this

variable [BorderedRiemannSurface X] {g : ℕ}
  {S S' : Linear.GluingSystem (Fin M.cover.size) 1} {B : Index.BranchedSystem X g S S'}

/-- **The values change by the factors** of a branched system with the charts, changes of frame
and structures of the model. -/
theorem fieldValue_eq (hchart : ∀ i, (B.chart i).toPartialEquiv = (M.cover.chart i).toPartialEquiv)
    (hchange : B.change = M.cover.frameChange M.centre)
    (hlead : B.lead = fun i x => M.rawLead i x (M.base, 0)) {i j : Fin M.cover.size} {q : X}
    (hj : q ∈ (B.chart j).source) (hi : q ∈ (B.chart i).source) :
    M.fieldValue F ϑ j ((B.chart j).toFun q) =
      B.factor j i q * M.fieldValue F ϑ i ((B.chart i).toFun q) := by
  have hfun : ∀ l, (B.chart l).toFun = (M.cover.chart l).toFun := fun l =>
    congrArg (fun e : PartialEquiv X ℂ => e.toFun) (hchart l)
  have hsrc : ∀ l, (B.chart l).source = (M.cover.chart l).source := fun l =>
    congrArg (fun e : PartialEquiv X ℂ => e.source) (hchart l)
  have hi' : q ∈ (M.cover.chart i).source := hsrc i ▸ hi
  have hj' : q ∈ (M.cover.chart j).source := hsrc j ▸ hj
  by_cases hE : q ∈ E
  · obtain rfl : j = i := M.cover.puncture_unique q (.inr hE) j i
      ((M.cover.source_eq j).subset hj').1 ((M.cover.source_eq i).subset hi').1
    rw [B.factor_self hj, one_mul]
  · rw [hfun, hfun, fieldValue_coord hj' hE, fieldValue_coord hi' hE, mul_left_comm]
    congr 1
    have hco : ∀ l, B.lead l (B.toBranchedCharts.coords l q) =
        M.rawLead l (equivRealProdCLM ((M.cover.chart l).toFun q)) (M.base, 0) := fun l => by
      rw [hlead, Index.BranchedCharts.coords, hfun]
    obtain ⟨hpi, -⟩ := B.lead_coords hi
    obtain ⟨hpj, -⟩ := B.lead_coords hj
    rw [← hco i, ← hco j]
    refine Index.lineFrame_injective hpj ?_
    rw [Index.lineFrame_lineCoord hpj, ← frameChange_fieldVector hi' hj' hE, ← hchange]
    have h := B.change_lineFrame hj hi
      (Index.lineCoord (B.lead i (B.toBranchedCharts.coords i q)) (M.fieldVector F i q))
    rw [Index.BranchedSystem.frameAt, Index.BranchedSystem.frameAt,
      Index.lineFrame_lineCoord hpi] at h
    exact h

omit [BorderedRiemannSurface X]

/-- In a chart at east infinity an angular field has the turned unit vector as value. -/
theorem fieldValue_east {i : Fin M.cover.size} (hi : ¬ Disjoint (M.cover.nbhd i) E) {q : X}
    (hq : q ∈ (M.cover.chart i).source) (hE : q ∉ E) {f : ℂ → ℝ}
    (hcomp : component F H.endChart (M.centre q) =
      spin f (H.endChart (M.centre q)) * H.endChart (M.centre q)) :
    M.fieldValue F ϑ i ((M.cover.chart i).toFun q) =
      Complex.exp (ϑ q * Complex.I) * spin f (H.endChart (M.centre q)) := by
  obtain ⟨hs, hne⟩ := centre_mem hq
  have hs' : M.centre q ∈ H.endChart.source := M.cover.readingChart_east hi ▸ hs
  rw [fieldValue_coord hq hE, Index.lineCoord_eq_lineCoordMap,
    fieldVector_eq (Adjunction.endChart_mem (H := H.1)) hs hs', M.cover.readingChart_east hi,
    fderiv_change_self hs', ContinuousLinearMap.id_apply, hcomp, SourceCover.readingFactor,
    if_neg hi, ← mul_assoc, mul_comm _ (spin f _), mul_assoc,
    inv_mul_cancel₀ (FlatSystem.endChart_ne_zero hs' (hne hE)), mul_one]
  have hlead : M.rawLead i (equivRealProdCLM ((M.cover.chart i).toFun q)) (M.base, 0)
      (fun _ => 1) 0 = Complex.I := by
    simp only [rawLead, if_neg hi, eastRaw, Strips.CurveModel.base]
    rw [standardLead_of_holomorphic ((M.east_data i hi).holomorphic _ (M.coord_mem hq))]
    simp [mulI, scalarEquiv]
  rw [hlead, scalarEquiv_symm_apply]
  simp only [Index.lineCoordMap, add_apply, ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.I_re, Complex.I_im, Complex.real_smul,
    Complex.ofReal_zero, sub_zero, Complex.ofReal_one, div_one, mul_one]
  rw [Complex.re_add_im]

/-- The values are those of the maps at the components. -/
theorem fieldValue_eq_fieldMap {i : Fin M.cover.size} {φ : OpenPartialHomeomorph H.Surface ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface) {z : ℂ}
    (hz : z ∈ (M.cover.chart i).target) (hE : (M.cover.chart i).invFun z ∉ E)
    (hzφ : M.centre ((M.cover.chart i).invFun z) ∈ φ.source) :
    M.fieldValue F ϑ i z = M.fieldMap ϑ i φ z
      (component F φ (M.centre ((M.cover.chart i).invFun z))) := by
  rw [fieldValue, if_neg hE, Index.lineCoord_eq_lineCoordMap,
    fieldVector_eq hφ (centre_mem ((M.cover.chart i).map_target' hz)).1 hzφ, scalarEquiv_symm_apply]
  simp [fieldMap]

/-- The maps are continuous off east infinity. -/
theorem continuousWithinAt_fieldMap (hϑ : ContinuousOn ϑ Eᶜ) (hEc : IsClosed E)
    {i : Fin M.cover.size} {φ : OpenPartialHomeomorph H.Surface ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface) {z₀ : ℂ}
    (hz₀ : z₀ ∈ (M.cover.chart i).target) (hE : (M.cover.chart i).invFun z₀ ∉ E)
    (hφ₀ : M.centre ((M.cover.chart i).invFun z₀) ∈ φ.source) :
    ContinuousWithinAt (M.fieldMap ϑ i φ) (M.cover.chart i).target z₀ := by
  set c := M.cover.chart i
  have hsymm : ContinuousWithinAt c.invFun c.target z₀ := c.continuousOn_invFun z₀ hz₀
  set ψ := M.cover.readingChart i
  have hac : ContinuousWithinAt (fun z => M.centre (c.invFun z)) c.target z₀ :=
    M.isCentre.continuous.continuousAt.comp_continuousWithinAt hsymm
  obtain ⟨hi₀, hne₀⟩ := centre_mem (c.map_target' hz₀)
  have hR : ContinuousWithinAt (fun z => M.cover.readingFactor M.centre i (c.invFun z)) c.target
      z₀ := by
    by_cases hi : Disjoint (M.cover.nbhd i) E
    · simp only [SourceCover.readingFactor, if_pos hi]
      exact ((contDiff_frame.continuous.comp
        Complex.continuous_re).continuousAt.comp_continuousWithinAt
        continuousWithinAt_id).congr
        (fun z hz => congrArg (fun y : ℂ => frame y.re) (c.right_inv' hz))
        (congrArg (fun y : ℂ => frame y.re) (c.right_inv' hz₀))
    · simp only [SourceCover.readingFactor, if_neg hi]
      exact (H.endChart.continuousAt (M.cover.readingChart_east hi ▸ hi₀)).comp_continuousWithinAt
        (f := fun z => M.centre (c.invFun z)) hac
  have hD : ContinuousWithinAt
      (fun z => fderiv ℝ (ψ ∘ φ.symm) (φ (M.centre (c.invFun z)))) c.target z₀ := by
    have hd : ContinuousOn (fun y => fderiv ℝ (ψ ∘ φ.symm) y) (φ.symm.trans ψ).source :=
      (FlatSystem.contDiffOn_change (contMDiffOn_chart hφ).2
        (M.cover.contMDiffOn_readingChart i).1).continuousOn_fderiv_of_isOpen
        (φ.symm.trans ψ).open_source (by simp)
    exact (hd.continuousAt ((φ.symm.trans ψ).open_source.mem_nhds
      ⟨φ.map_source hφ₀, show φ.symm (φ (M.centre (c.invFun z₀))) ∈ ψ.source by
        rw [φ.left_inv hφ₀]; exact hi₀⟩)).comp_continuousWithinAt
        (f := fun z => φ (M.centre (c.invFun z))) ((φ.continuousAt hφ₀).comp_continuousWithinAt
          (f := fun z => M.centre (c.invFun z)) hac)
  have hmaps : MapsTo equivRealProdCLM c.target (HeegaardFloer.strip ∩ chartPart c) :=
    fun z hz => by
      have := M.coord_mem (c.map_target' hz)
      rwa [c.right_inv' hz] at this
  have hp : ContinuousWithinAt (fun z =>
    M.rawLead i (equivRealProdCLM z) (M.base, 0) (fun _ => 1) 0)
      c.target z₀ :=
    (continuous_apply 0).continuousAt.comp_continuousWithinAt
      ((((M.contDiffOn_rawLead_base i).continuousOn _ (hmaps hz₀)).comp
        equivRealProdCLM.continuous.continuousWithinAt hmaps).clm_apply continuousWithinAt_const)
  have hlin : ContinuousWithinAt (fun z => Index.lineCoordMap
      (M.rawLead i (equivRealProdCLM z) (M.base, 0) (fun _ => 1) 0)) c.target z₀ :=
    (Index.continuousOn_lineCoordMap.continuousAt ((isOpen_ne.preimage
      Complex.continuous_im).mem_nhds (M.rawLead_facts (hmaps hz₀)
        (mem_ball_self M.radius_pos)).2.ne')).comp_continuousWithinAt
      (f := fun z => M.rawLead i (equivRealProdCLM z) (M.base, 0) (fun _ => 1) 0) hp
  have hϑc : ContinuousWithinAt (fun z => Complex.exp (ϑ (c.invFun z) * Complex.I)) c.target z₀ :=
    (((Complex.continuous_ofReal.continuousAt.comp (hϑ.continuousAt
      (hEc.isOpen_compl.mem_nhds hE))).comp_continuousWithinAt hsymm).mul
        continuousWithinAt_const).cexp
  exact hϑc.smul (hlin.clm_comp
    ((hR.inv₀ (SourceCover.readingFactor_ne_zero hi₀ (hne₀ hE))).smul hD))

/-- **Continuity.**  If the field is continuous and the turn is continuous off east infinity and
undoes near it the turn of the field, the values are continuous. -/
theorem continuousOn_fieldValue (hF : IsContinuousField F) (hϑ : ContinuousOn ϑ Eᶜ)
    (hEc : IsClosed E)
    (hturn : ∀ e ∈ E, ∀ᶠ q in 𝓝 e, q ∉ E → ∀ i, q ∈ (M.cover.chart i).source →
      e ∈ M.cover.nbhd i → M.fieldValue F ϑ i ((M.cover.chart i).toFun q) = 1)
    (i : Fin M.cover.size) : ContinuousOn (M.fieldValue F ϑ i) (M.cover.chart i).target := by
  intro z₀ hz₀
  set c := M.cover.chart i
  have hsymm : ContinuousWithinAt c.invFun c.target z₀ := c.continuousOn_invFun z₀ hz₀
  by_cases hE : c.invFun z₀ ∈ E
  · refine (continuousWithinAt_const (b := (1 : ℂ))).congr_of_eventuallyEq ?_ (if_pos hE)
    filter_upwards [hsymm.eventually (hturn _ hE), self_mem_nhdsWithin] with z hz hzt
    by_cases hzE : c.invFun z ∈ E
    · exact if_pos hzE
    · have := hz hzE i (c.map_target' hzt) ((M.cover.source_eq i).subset (c.map_target' hz₀)).1
      rwa [c.right_inv' hzt] at this
  set φ := chartAt ℂ (M.centre (c.invFun z₀))
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface := IsManifold.chart_mem_maximalAtlas _
  have hφ₀ : M.centre (c.invFun z₀) ∈ φ.source := mem_chart_source _ _
  have hac : ContinuousWithinAt (fun z => M.centre (c.invFun z)) c.target z₀ :=
    M.isCentre.continuous.continuousAt.comp_continuousWithinAt hsymm
  refine ((continuousWithinAt_fieldMap hϑ hEc hφ hz₀ hE hφ₀).clm_apply
    (((hF φ hφ).continuousAt (φ.open_source.mem_nhds hφ₀)).comp_continuousWithinAt
      (f := fun z => M.centre (c.invFun z)) hac)).congr_of_eventuallyEq ?_
    (fieldValue_eq_fieldMap hφ hz₀ hE hφ₀)
  filter_upwards [self_mem_nhdsWithin, hsymm.preimage_mem_nhdsWithin (hEc.isOpen_compl.mem_nhds hE),
    hac.preimage_mem_nhdsWithin (φ.open_source.mem_nhds hφ₀)] with z hz hzE hzφ
  exact fieldValue_eq_fieldMap hφ hz hzE hzφ

end CurveModel

end BorderedFloer.Isotopy
