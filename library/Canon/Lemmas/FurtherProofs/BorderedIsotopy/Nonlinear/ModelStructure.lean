/-
The structures of the fibre along a family in a model.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ModelStructure
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.ModelFibre

/-!
# Structures along a family

A family with small values stands for a map of the source.  Off east infinity the path of
structures at that map, read in the fibre coordinates of each chart at the value of the family, is
a field of complex structures that the changes of frame along the centre carry into each other.
Where the cut-off of a chart is one it is the leading coefficient of the model at that value, so
the values change covariantly by the frames built from it.

## Main definitions

* `BorderedFloer.Isotopy.CurveModel.valueStructure`: the fields.

## Main results

* `BorderedFloer.Isotopy.CurveModel.isFibreStructure_valueStructure`: they intertwine.
* `BorderedFloer.Isotopy.CurveModel.lead_cutPatch_eq_valueStructure`: the leading coefficient.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover
open StableMappingClass.Moduli BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

/-- The structures that the twist pulls back are almost complex. -/
theorem Twist.isAlmostComplexPath_pull {k : ℕ} {Z : PointedMatchedCircle k}
    {H : AnalyticBorderedDiagram Z} (T : Twist H) (z : ℂ) {V : Set H.Surface}
    {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} (hJ : J ∈ H.structuresSplitOver V) :
    IsAlmostComplexPath 𝓘(ℝ, ℂ) (T.pull z J) :=
  (T.pull_mem z (disjoint_empty _) (show J ∈ H.structuresSplitOver ∅ from
    ⟨hJ.1, fun s hs => ⟨(hJ.2 s hs).1, fun a ha => absurd ha (notMem_empty a)⟩⟩)).1

namespace CurveModel

open Linear

/-- The linear maps of the fibre. -/
private abbrev Fib := (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The undeformed equation at the point of a family, pulled back to the fibre of a chart. -/
def valueStructure (η : Fin M.cover.size → TR.StripSections 1 p) (i : Fin M.cover.size) (q : X) :
    Fib :=
  pullLead (M.fibre i)
    (equationLead (M.cover.readingChart i) J (chartModel M.data M.disc M.scale i))
    (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))
    (M.base, M.cover.patch (M.cover.frameChange M.centre) η i q)

variable [BorderedRiemannSurface X] (hv : IsStripMap v Pm Pp)
include hv

omit [BorderedRiemannSurface X] in
/-- The projection at a point of a chart, as the reference deformation, stays over the strip. -/
private theorem deform_re_mem {i : Fin M.cover.size} {q : X} (hq : q ∈ (M.cover.chart i).source) :
    (M.data.deform M.base.2 q).re ∈ Icc (0 : ℝ) 1 := by
  rw [show M.base.2 = 0 from rfl, DeformationData.deform_zero]
  exact hv.strip q (disjoint_left.1 (M.cover.disjoint_source i) hq)

omit [BorderedRiemannSurface X] hv in
/-- At the reference parameter the model is holomorphic under the chart. -/
private theorem wirtingerBar_model {i : Fin M.cover.size} {x : ℝ × ℝ}
    (hx : x ∈ strip ∩ chartPart (M.cover.chart i)) :
    wirtingerBar (chartModel M.data M.disc M.scale i M.base.2)
      (Complex.equivRealProdCLM.symm x) = 0 := by
  by_cases hi : Disjoint (M.cover.nbhd i) E
  exacts [(M.flat_data i hi).holomorphic x hx, (M.east_data i hi).holomorphic x hx]

omit [BorderedRiemannSurface X] hv in
/-- The undeformed equation at a point of a chart is the path at the projection. -/
private theorem equationLead_base {i : Fin M.cover.size} {q : X}
    (hq : q ∈ (M.cover.chart i).source) (y : Fin 1 → ℂ) :
    equationLead (M.cover.readingChart i) J (chartModel M.data M.disc M.scale i)
        (Complex.equivRealProdCLM ((M.cover.chart i).toFun q)) (M.base, y) =
      scalarEquiv.symm.toContinuousLinearMap.comp
        ((chartCoeff (M.cover.readingChart i) (fun _ => H.twist.pull (v q) (J p₀) (v q).re)
          (0, scalarEquiv y)).comp scalarEquiv.toContinuousLinearMap) := by
  rw [equationLead, twistedCoeff,
    deformedCoeff_of_holomorphic _ _ (M.wirtingerBar_model (M.coord_mem hq)),
    show Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM ((M.cover.chart i).toFun q)) =
      (M.cover.chart i).toFun q from ContinuousLinearEquiv.symm_apply_apply _ _,
    M.model_coord _ hq, show M.base.2 = 0 from rfl, DeformationData.deform_zero]
  rfl

omit [BorderedRiemannSurface X] in
/-- **The leading coefficient.**  Where the cut-off is one it is the structure at the value. -/
theorem lead_eq_valueStructure {η : Fin M.cover.size → TR.StripSections 1 p}
    {i : Fin M.cover.size} {q : X} (hq : q ∈ (M.cover.chart i).source) (hE : q ∉ E)
    (h1 : M.cutoff i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q)) = 1)
    (hw : ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < M.radius) :
    M.lead i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))
        (M.base, M.cover.patch (M.cover.frameChange M.centre) η i q) =
      M.valueStructure η i q :=
  M.lead_eq (z := (M.base, _)) (M.coord_mem hq) (by rwa [M.chartPoint_coord hq]) h1
    M.isOpen_domain.2 (by rw [M.chartPoint_coord hq]; exact M.deform_re_mem hv hq)
    (mem_ball_zero_iff.2 hw)

omit [BorderedRiemannSurface X] in
/-- On the support of a plateau, at the cut-off patched value, it is the structure. -/
theorem lead_cutPatch_eq_valueStructure {η : Fin M.cover.size → TR.StripSections 1 p}
    {i : Fin M.cover.size} {q : X} (hq : q ∈ (M.cover.chart i).source) (hE : q ∉ E)
    (hp : q ∈ tsupport (M.cover.plateau i))
    (hw : ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < M.radius) :
    M.lead i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))
        (M.base, M.cover.cutPatch (M.cover.frameChange M.centre) η i (M.cutoff i)
          (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))) =
      M.valueStructure η i q := by
  rw [SourceCover.cutPatch, M.cutoff_one i q hq hp, one_smul, chartField_coord _ _ hq]
  exact M.lead_eq_valueStructure hv hq hE (M.cutoff_one i q hq hp) hw

omit [BorderedRiemannSurface X] in
/-- The structures square to minus one. -/
private theorem valueStructure_sq {η : Fin M.cover.size → TR.StripSections 1 p}
    {i : Fin M.cover.size} {q : X} (hq : q ∈ (M.cover.chart i).source) (hE : q ∉ E)
    (hw : ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < M.radius) (w : Fin 1 → ℂ) :
    M.valueStructure η i q (M.valueStructure η i q w) = -w := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  obtain ⟨hinv, hmem⟩ := M.isInvertible_fibre (M.coord_mem hq)
    (by rwa [M.chartPoint_coord hq]) (mem_ball_zero_iff.2 hw)
  have hre : (chartModel M.data M.disc M.scale i M.base.2 (Complex.equivRealProdCLM.symm
      (Complex.equivRealProdCLM ((M.cover.chart i).toFun q)))).re ∈ Icc (0 : ℝ) 1 := by
    rw [ContinuousLinearEquiv.symm_apply_apply, M.model_coord _ hq]
    exact M.deform_re_mem hv hq
  exact pullLead_sq (z := (M.base, M.cover.patch (M.cover.frameChange M.centre) η i q))
    (j := equationLead (M.cover.readingChart i) J (chartModel M.data M.disc M.scale i)) hinv
    (deformedCoeff_sq ((M.cover.readingChart i).mem_maximalAtlas_of_contMDiffOn
      (M.cover.contMDiffOn_readingChart i).1 (M.cover.contMDiffOn_readingChart i).2)
      (H.twist.isAlmostComplexPath_pull _ (M.split p₀ M.isOpen_params.2.1))
      (M.wirtingerBar_model (M.coord_mem hq)) hre hmem) w

omit [BorderedRiemannSurface X] hv in
/-- Where changes of frame keep the points they carry the structures into each other. -/
private theorem valueStructure_intertwine
    (hL : M.cover.IsFrame (M.cover.frameChange M.centre)) {δ : ℝ} (hδ : M.IsChangeRadius δ)
    {η : Fin M.cover.size → TR.StripSections 1 p} {i j : Fin M.cover.size} {q : X}
    (hi : q ∈ (M.cover.chart i).source) (hj : q ∈ (M.cover.chart j).source) (hE : q ∉ E)
    (hwi : ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < M.radius)
    (hwj : ‖M.cover.patch (M.cover.frameChange M.centre) η j q‖ < δ) (w : Fin 1 → ℂ) :
    M.valueStructure η i q (M.cover.frameChange M.centre i j q w) =
      M.cover.frameChange M.centre i j q (M.valueStructure η j q w) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  set L := M.cover.frameChange M.centre i j q
  set a := M.cover.patch (M.cover.frameChange M.centre) η i q with ha
  set b := M.cover.patch (M.cover.frameChange M.centre) η j q with hb
  have hab : L b = a := M.cover.frame_patch hL η hi hj
  set φ := M.cover.readingChart j
  set ψ := M.cover.readingChart i
  set xi := Complex.equivRealProdCLM ((M.cover.chart i).toFun q)
  set xj := Complex.equivRealProdCLM ((M.cover.chart j).toFun q)
  have hmax : ∀ l, M.cover.readingChart l ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface :=
    fun l => (M.cover.readingChart l).mem_maximalAtlas_of_contMDiffOn
      (M.cover.contMDiffOn_readingChart l).1 (M.cover.contMDiffOn_readingChart l).2
  obtain ⟨hIi, -⟩ := M.isInvertible_fibre (w := a) (M.coord_mem hi)
    (by rwa [M.chartPoint_coord hi]) (mem_ball_zero_iff.2 hwi)
  obtain ⟨hIj, -⟩ := M.isInvertible_fibre (w := b) (M.coord_mem hj)
    (by rwa [M.chartPoint_coord hj]) (mem_ball_zero_iff.2 (hwj.trans_le hδ.le_radius))
  have hbj : M.point j q b ∈ φ.source := M.point_mem hj (hwj.trans_le hδ.le_radius)
  have hbi : M.point j q b ∈ ψ.source := by
    rw [← hδ.point_change j i q ⟨hj, hi⟩ hE b hwj, hab]
    exact M.point_mem hi hwi
  have hfj : scalarEquiv (M.fibre j xj b) = φ (M.point j q b) := by
    rw [M.scalarEquiv_fibre, M.chartPoint_coord hj]
  have hov : φ (M.point j q b) ∈ chartOverlap φ ψ :=
    ⟨φ.map_source hbj, by rw [mem_preimage, φ.left_inv hbj]; exact hbi⟩
  obtain ⟨hIT, hT⟩ := chartCoeff_intertwine (hmax j) (hmax i)
    (fun _ => H.twist.pull (v q) (J p₀) (v q).re) 0 hov
  rw [φ.left_inv hbj] at hT
  set T := fderiv ℝ (ψ ∘ φ.symm) (φ (M.point j q b))
  set Φ : (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun y => scalarEquiv.symm ((ψ ∘ φ.symm) (scalarEquiv y))
  have hΦ : HasFDerivAt Φ (scalarEquiv.symm.toContinuousLinearMap.comp
      (T.comp scalarEquiv.toContinuousLinearMap)) (M.fibre j xj b) := by
    refine scalarEquiv.symm.hasFDerivAt.comp _
      (HasFDerivAt.comp (g := ψ ∘ φ.symm) (g' := T) _ ?_ scalarEquiv.hasFDerivAt)
    rw [hfj]
    exact (differentiableAt_of_isInvertible_fderiv hIT).hasFDerivAt
  have hev : (fun c => M.fibre i xi (L c)) =ᶠ[𝓝 b] fun c => Φ (M.fibre j xj c) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hwj] with c hc
    apply scalarEquiv.injective
    rw [M.scalarEquiv_fibre, M.chartPoint_coord hi, ContinuousLinearEquiv.apply_symm_apply,
      Function.comp_apply, M.scalarEquiv_fibre, M.chartPoint_coord hj,
      φ.left_inv (M.point_mem hj (hc.trans_le hδ.le_radius)),
      hδ.point_change j i q ⟨hj, hi⟩ hE c hc]
  have hGi : HasFDerivAt (M.fibre i xi) (fderiv ℝ (M.fibre i xi) a) (L b) := by
    rw [hab]
    exact (differentiableAt_of_isInvertible_fderiv hIi).hasFDerivAt
  have hder : ∀ e, fderiv ℝ (M.fibre i xi) a (L e) =
      scalarEquiv.symm (T (scalarEquiv (fderiv ℝ (M.fibre j xj) b e))) := by
    have h1 := hGi.comp b L.hasFDerivAt
    have h2 := (hΦ.comp b
      (differentiableAt_of_isInvertible_fderiv hIj).hasFDerivAt).congr_of_eventuallyEq
        (f₁ := M.fibre i xi ∘ L) hev
    exact fun e => congrArg (fun D : Fib => D e) (h1.unique h2)
  have hval : scalarEquiv (M.fibre i xi a) = ψ (M.point j q b) := by
    rw [M.scalarEquiv_fibre, M.chartPoint_coord hi, ← hab, hδ.point_change j i q ⟨hj, hi⟩ hE b hwj]
  simp only [valueStructure, pullLead, ContinuousLinearMap.comp_apply, ← ha, ← hb,
    M.equationLead_base hi, M.equationLead_base hj]
  rw [hIi.inverse_apply_eq, hder, hder, ContinuousLinearEquiv.coe_coe, hval, hfj]
  exact congrArg scalarEquiv.symm ((hT _).trans (congrArg T ((congrArg scalarEquiv
    (hIj.self_apply_inverse _)).trans (scalarEquiv.apply_symm_apply _)).symm))

/-- **Structures of the fibre.**  For smooth families with values so small that the changes of
frame keep their points the fields square to minus one, are smooth off east infinity and are
carried into each other by the changes of frame. -/
theorem isFibreStructure_valueStructure
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
    {δ : ℝ} (hδ : M.IsChangeRadius δ)
    {η : Fin M.cover.size → TR.StripSections 1 p}
    (hη : ∀ i, ContDiffOn ℝ ∞ (CR.rep (η i)) strip)
    (hsmall : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < δ) :
    M.cover.IsFibreStructure (M.cover.frameChange M.centre) (M.valueStructure η) := by
  have hL := M.isFrame hbd hv
  have hw : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < M.radius :=
    fun i q hq => (hsmall i q hq).trans_le hδ.le_radius
  have hint : ∀ i j, ∀ q ∈ ((M.cover.chart i).source ∩ (M.cover.chart j).source) \ E, ∀ w,
      M.valueStructure η i q (M.cover.frameChange M.centre i j q w) =
        M.cover.frameChange M.centre i j q (M.valueStructure η j q w) := fun i j q hq w =>
    M.valueStructure_intertwine hL hδ hq.1.1 hq.1.2 hq.2 (hw i q hq.1.1)
      (hsmall j q hq.1.2) w
  refine ⟨fun i q hq w => M.valueStructure_sq hv hq.1 hq.2 (hw i q hq.1) w,
    fun i j _ q hq w => hint i j q hq w, fun i q hq => ?_⟩
  obtain ⟨l, hl⟩ : ∃ l, M.cover.plateau l q ≠ 0 := by
    by_contra h
    push Not at h
    simpa [h] using M.cover.sum_plateau_mul_psi q
  set S : Set X := ((M.cover.chart i).source \ E) ∩
    ((M.cover.chart l).source ∩ {r | M.cover.plateau l r ≠ 0}) with hS
  have hql := M.cover.mem_source hq.1 (M.cover.plateau_subset l (subset_tsupport _ hl))
  have hSq : S ∈ 𝓝[(M.cover.chart i).source \ E] q :=
    inter_mem_nhdsWithin _ (inter_mem ((M.cover.chart l).open_source.mem_nhds hql)
      ((isOpen_ne_fun (M.cover.plateau l).contMDiff.continuous continuous_const).mem_nhds hl))
  have heq : ∀ r ∈ S, M.valueStructure η i r = (M.cover.frameChange M.centre i l r).comp
      ((M.lead l (Complex.equivRealProdCLM ((M.cover.chart l).toFun r))
        (M.base, M.cover.patch (M.cover.frameChange M.centre) η l r)).comp
          (M.cover.frameChange M.centre l i r)) := fun r hr => by
    obtain ⟨⟨hri, hrE⟩, hrl, hp⟩ := hr
    rw [M.lead_eq_valueStructure hv hrl hrE
      (M.cutoff_one l r hrl (subset_tsupport _ hp)) (hw l r hrl)]
    refine ContinuousLinearMap.ext fun w => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← hint i l r ⟨⟨hri, hrl⟩, hrE⟩,
      ← ContinuousLinearMap.comp_apply (M.cover.frameChange M.centre i l r),
      M.cover.frame_comp hL hri hrl hri, hL.self i r hri, ContinuousLinearMap.id_apply]
  have hlead : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, Fib) ∞ (fun r => M.lead l
      (Complex.equivRealProdCLM ((M.cover.chart l).toFun r))
        (M.base, M.cover.patch (M.cover.frameChange M.centre) η l r)) S :=
    (contMDiffOn_iff_contDiffOn.2 (M.isSmoothStripCoeff l).contDiffOn_lead).comp
      ((Complex.equivRealProdCLM.contDiff.contMDiff.comp_contMDiffOn
        ((contMDiffOn_stripChart hv (M.cover.chart l) (M.cover.disjoint_source l)).mono
          fun r hr => hr.2.1)).prodMk_space
        (contMDiffOn_const.prodMk_space ((M.cover.contMDiffOn_patch hv hL hη l).mono
          fun r hr => hr.2.1)))
      fun r hr => ⟨(M.coord_mem hr.2.1).1, M.isOpen_domain.2,
        mem_ball_zero_iff.2 (hw l r hr.2.1)⟩
  have hsm := (((hL.smooth i l).mono fun r hr => ⟨⟨hr.1.1, hr.2.1⟩, hr.1.2⟩).clm_comp
    (hlead.clm_comp ((hL.smooth l i).mono fun r hr => ⟨⟨hr.2.1, hr.1.1⟩, hr.1.2⟩))).congr heq
  exact (hsm q (mem_of_mem_nhdsWithin hq hSq)).mono_of_mem_nhdsWithin hSq

end CurveModel

end BorderedFloer.Isotopy
