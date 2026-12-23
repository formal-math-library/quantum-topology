/-
The linearisation of a model at a family of decaying values.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ModelOperator
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.ModelEnds
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.ModelStructure

/-!
# The linearisation at a family

At a family of smooth decaying small values the linearised equation of a model has on each strip
the leading coefficient at the reading.  Where the readings are glued it is the coefficient at the
patched value cut off in the chart, and these are the structures along the family on the supports
of the plateaus.  So, with values glued by the frames of these structures, the linearisation is the
glued operator of coefficients of model operators, and it is Fredholm.

## Main definitions

* `BorderedFloer.Isotopy.CurveModel.operatorLead`,
  `BorderedFloer.Isotopy.CurveModel.operatorZero`: the coefficients.

## Main results

* `BorderedFloer.Isotopy.CurveModel.isModelCoeff_operator`: they are coefficients of a model.
* `BorderedFloer.Isotopy.CurveModel.exists_isFredholm_operator`: the operator is Fredholm.
* `BorderedFloer.Isotopy.CurveModel.fderiv_gluedMap_eq_modelOperator`: it is the linearisation.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace BorderedFloer.Isotopy.CurveModel

open Strips

open Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The leading coefficient of a chart at the patched values, cut off. -/
def operatorLead (η : Fin M.cover.size → TR.StripSections 1 p) (j : Fin M.cover.size)
    (x : ℝ × ℝ) : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  M.lead j x (M.base, M.cover.cutPatch (M.cover.frameChange M.centre) η j (M.cutoff j) x)

variable [BorderedRiemannSurface X] [CompactSpace X] (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/-- The term of order zero of the linearised equation of a chart at the reading of a family. -/
def operatorZero (η : Fin M.cover.size → TR.StripSections 1 p) (j : Fin M.cover.size) :
    ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  TR.linZero (M.lead j) (M.zero j) (readAt (M.cover.reading hv (M.isFrame hbd hv)) j (M.base, η))
    fun x => fderivWithin ℝ (CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η j))
      strip x (0, 1)

variable {η : Fin M.cover.size → TR.StripSections 1 p}
  (hη : ∀ i, IsSmoothDecaying (CR.rep (η i)))
include hη

/-- **The coefficients are those of model operators.** -/
theorem isModelCoeff_operator (hp : 2 < p) (hp' : p ≠ ⊤)
    (hsmall : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < M.radius)
    (hz : (M.base, η) ∈
      gluedDomain (M.cover.reading hv (M.isFrame hbd hv)) M.domain fun _ => M.radius)
    (j : Fin M.cover.size) :
    IsModelCoeff (M.operatorLead η j) (M.operatorZero hv hbd η j) := by
  have hcut := M.cutoff_facts j
  have hf := M.cover.isSmoothDecaying_cutPatch hv (M.isFrame hbd hv) hη j hcut.1.contDiffOn
    (fun x hx hr => nhdsWithin_le_nhds
      (notMem_tsupport_iff_eventuallyEq.1 fun h => hr (hcut.2.2 ⟨h, hx⟩)))
    fun x _ ht h => by
      have h' := M.cutoff_one j _ ((M.cover.chart j).map_target' ht)
        (subset_tsupport _ (by rw [Function.mem_support, h]; exact one_ne_zero))
      rwa [(M.cover.chart j).right_inv' ht, ContinuousLinearEquiv.apply_symm_apply] at h'
  have hinit : ∀ x, ‖M.cover.cutPatch (M.cover.frameChange M.centre) η j (M.cutoff j) x‖ <
      M.radius := fun x => by
    by_cases hxt : toC x ∈ (M.cover.chart j).target
    · exact (M.norm_cutPatch_le η j x).trans_lt
        (by rw [chartField_of_mem _ _ hxt]; exact hsmall j _ ((M.cover.chart j).map_target' hxt))
    · refine (M.norm_cutPatch_le η j x).trans_lt ?_
      rw [chartField_of_notMem _ _ hxt, norm_zero]
      exact M.radius_pos
  exact M.isModelCoeff_lead_zero hv hp hp' j hf (fun x _ => hinit x) (hz.2 j)
    (M.readingDeriv_facts hv hbd hη hp' j).1 (M.readingDeriv_facts hv hbd hη hp' j).2

/-- On a strip the derivative of the equation in the section is the operator at the reading. -/
theorem fderiv_stripMap_reading [FiniteDimensional ℝ P] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hz : (M.base, η) ∈
      gluedDomain (M.cover.reading hv (M.isFrame hbd hv)) M.domain fun _ => M.radius)
    (j : Fin M.cover.size) :
    (fderiv ℝ (TR.stripMap (M.lead j) (M.zero j))
        (readAt (M.cover.reading hv (M.isFrame hbd hv)) j (M.base, η))).comp
          (ContinuousLinearMap.inr ℝ (P × M.data.Parameter) (TR.StripSections 1 p)) =
      chartOperator p (TR.linLead (M.lead j)
        (readAt (M.cover.reading hv (M.isFrame hbd hv)) j (M.base, η)))
        (M.operatorZero hv hbd η j) := by
  obtain ⟨hζc, hζ0⟩ := M.readingDeriv_facts hv hbd hη hp' j
  refine (M.isSmoothStripCoeff j).fderiv_stripMap_comp_inr hp hp' (hz.2 j) hζc hζ0 ?_
  rw [readAt_apply]
  exact TR.jet_snd_snd_ae_eq ((M.cover.isSmoothDecaying_reading hv (M.isFrame hbd hv) hp' hη
    j).smooth.of_le (by simp))

omit hη in
/-- The leading coefficient at a reading is the one at the patched values where the gluing
matrix sees it. -/
private theorem linLead_reading (hp' : p ≠ ⊤) {j : Fin M.cover.size} {q : X}
    (hq : q ∈ (M.cover.chart j).source) (h0 : M.cover.psi j q ≠ 0) :
    TR.linLead (M.lead j) (readAt (M.cover.reading hv (M.isFrame hbd hv)) j (M.base, η))
        (Complex.equivRealProdCLM ((M.cover.chart j).toFun q)) =
      M.operatorLead η j (Complex.equivRealProdCLM ((M.cover.chart j).toFun q)) := by
  obtain ⟨hc, hp1⟩ := M.cutoff_eq_one (M.coord_mem hq) (by rwa [M.chartPoint_coord hq])
  rw [M.chartPoint_coord hq] at hp1
  rw [TR.linLead, readAt_apply, operatorLead, SourceCover.cutPatch,
    M.cover.rep_reading hv (M.isFrame hbd hv) hp' η j hq, hc, hp1, chartField_coord _ _ hq]

/-- **The linearisation.**  For every frame of values the derivative of the glued equation of the
model at the family is the glued operator. -/
theorem fderiv_gluedMap_eq_modelOperator [FiniteDimensional ℝ P] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hsmall : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < M.radius)
    (hz : (M.base, η) ∈
      gluedDomain (M.cover.reading hv (M.isFrame hbd hv)) M.domain fun _ => M.radius)
    {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hL' : M.cover.IsFrame L') (θ : (M.cover.system hv (M.isFrame hbd hv)).sections p) :
    fderiv ℝ (gluedMap (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.gluing hv hL') M.lead
        M.zero) (M.base, η) (0, θ.1) =
      ((M.cover.system hv (M.isFrame hbd hv)).operator (M.cover.system hv hL') p
        (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.cutoff hv hL') (M.operatorLead η)
        (M.operatorZero hv hbd η) θ).1 :=
  ((fderiv_gluedMap_apply hp hp' (fun j => M.isSmoothStripCoeff j) M.isOpen_domain.1 hz
      (M.fderiv_stripMap_reading hv hbd hη hp hp' hz) θ.1).trans
    (M.cover.gluing_operator_congr hv hL' hp'
      (fun j => by
        obtain ⟨h1, h2⟩ := M.readingDeriv_facts hv hbd hη hp' j
        obtain ⟨hJ, hA, hb, -⟩ :=
          (M.isSmoothStripCoeff j).linCoeff_props hp hp' (hz.2 j) h1 h2
        exact ⟨hJ, hA, hb⟩)
      (fun j => (M.isModelCoeff_operator hv hbd hη hp hp' hsmall hz j).isCoeff)
      (fun j q hq h0 => M.linLead_reading hv hbd hp' hq h0) _)).trans
    (M.cover.coe_operator_eq_gluing hv (M.isFrame hbd hv) hL' hp' θ).symm

omit hη in
/-- **The operator is Fredholm** when the values are glued by the frames of the structures along
the family, for values so small that the changes of frame keep their points. -/
theorem exists_isFredholm_operator (hp : 2 < p) (hp' : p ≠ ⊤) {δ : ℝ} (hδ : M.IsChangeRadius δ)
    {η : Fin M.cover.size → TR.StripSections 1 p} (hη : ∀ i, IsSmoothDecaying (CR.rep (η i)))
    (hsmall : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < δ)
    (hz : (M.base, η) ∈
      gluedDomain (M.cover.reading hv (M.isFrame hbd hv)) M.domain fun _ => M.radius) :
    ∃ hL' : M.cover.IsFrame
        (M.cover.valueFrame (M.cover.frameChange M.centre) (M.valueStructure η)),
      IsFredholm ((M.cover.system hv (M.isFrame hbd hv)).operator (M.cover.system hv hL') p
        (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.cutoff hv hL') (M.operatorLead η)
        (M.operatorZero hv hbd η)) := by
  have hK := M.isFibreStructure_valueStructure hv hbd hδ (fun i => (hη i).smooth) hsmall
  have hw : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < M.radius :=
    fun i q hq => (hsmall i q hq).trans_le hδ.le_radius
  refine ⟨SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK,
    M.cover.isFredholm_operator hv (M.isFrame hbd hv) _ hp hp'
      (M.isModelCoeff_operator hv hbd hη hp hp' hw hz)
      (SourceCover.isCovariant_valueFrame (M.isFrame hbd hv) hK fun i q hq hpl =>
        M.lead_cutPatch_eq_valueStructure hv hq.1 hq.2 hpl (hw i q hq.1))⟩

end BorderedFloer.Isotopy.CurveModel
