/-
Zeros through a collision solve the equation of a twisted curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsEquation
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.EndModelsRegular
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.ZeroPerturbation

/-!
# The equation of the twisted maps through a collision

At a small family of sections at which the equations with offsets of a model of a twisted curve
hold the map solves the equation of a twisted curve on the deformed source: in the discs, where
nothing moves, it is holomorphic in the chart at the puncture, off their inner parts it is the map
of the model.

## Main definitions

* `BorderedFloer.Isotopy.East.LevelSplit.SolvesEquations`: the equations with offsets hold.

## Main results

* `BorderedFloer.Isotopy.East.LevelSplit.solvesAt_splitCurve`: the equation.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer StripCover FloerAnalysis EuclideanHalfSpace
open StableMappingClass.Moduli BorderedRiemannSurface DiscBranchedCover

noncomputable section

namespace BorderedFloer.Isotopy.East.LevelSplit

open Strips Strips.East Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (S : LevelSplit M t₀)
  [BorderedRiemannSurface X] [CompactSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/-- The equations with offsets hold almost everywhere where the cut-off functions are not zero. -/
def SolvesEquations (δ : Fin 2 → ℝ)
    (z : (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)) : Prop :=
  ∀ i, ∀ᵐ x ∂volume.restrict strip, toC x ∈ (M.cover.chart i).target →
    M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 →
    TR.jetExpr (M.lead i) (S.zero δ i) x
      (z.1, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p z.2 i) x) = 0

variable (hp : 2 < p) (hp' : p ≠ ⊤) {δ : Fin 2 → ℝ}
  {z : (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)} (hz : z.1 ∈ M.domain)
  (hre : ∀ q ∉ (𝓡∂ 2).boundary X, (M.data.deform z.1.2 q).re ∈ Ioo (0 : ℝ) 1) {d : ℝ}
  (hη : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p z.2 i) x‖ ≤ d)
  (hzero : S.SolvesEquations hv hbd δ z)
include hp hp' hz hre hη hzero

/-- In a disc, where nothing moves. -/
private theorem solvesAt_of_mem (hE : E ⊆ (𝓡∂ 2).boundary X) (hd : d < M.radius)
    (hδ : S.IsSmallOffset δ) {q r : X} (hq : q ∈ S.level) (hr : r ∈ S.disc q) :
    SolvesAt H M.data (J z.1.1) z.1.2 (S.splitCurve δ z.2) r := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have hL := M.isFrame hbd hv
  set i := S.chart q
  set C := M.cover.chart i
  set ξ := combine (M.cover.reading hv hL) p z.2 i
  have hm := S.isMergeDisc hq
  have hpr : ∀ r ∈ S.disc q, M.cover.patch (M.cover.frameChange M.centre) z.2 i r =
      CR.rep ξ (Complex.equivRealProdCLM (C.toFun r)) := fun r hr =>
    (M.patch_eq_rep hv hp' hL z.2 hr.1 (subset_tsupport _
      (show M.cover.psi i r ≠ 0 from (S.psi_ne_zero_iff hq hr _).2 rfl))).symm
  have hval := fun r (hr : r ∈ S.disc q) =>
    Strips.East.LevelSplit.splitCurve_mem hδ hq hr (η := z.2) (by
    rw [hpr r hr]
    exact (hη i _).trans_lt hd)
  refine Strips.SolvesAt.congr_of_eventuallyEq (f := S.splitCurve δ z.2)
    (fun e he a ha ht hpe => ?_) ?_
  swap
  · filter_upwards [(S.isOpen_disc q).mem_nhds hr] with r hr
    exact H.twist.toFun_of_notMem _ _ (disjoint_right.1 H.twist.disjoint_support (hval r hr).1)
  subst hpe
  have hint : param e a ∉ (𝓡∂ 2).boundary X := fun h => ha.ne' (by
    have h1 := (coord_im_eq_zero_iff he (param_mem_source e ⟨ha.le, ht⟩)).2 h
    rwa [coord_param e ⟨ha.le, ht⟩] at h1)
  have hpart : openMergeRegion t₀ S.radius ⊆ strip := fun x hx =>
    mem_strip_of_mem_mergeRegion hm.radius.2 (openMergeRegion_spec hx).1
  have hx : Complex.equivRealProdCLM (C.toFun (param e a)) ∈ openMergeRegion t₀ S.radius := by
    have h := (M.mem_weightPart_coord hr.1 hint (fun h => hint (hE h))
      ((S.psi_ne_zero_iff hq hr _).2 rfl)).1.1.1
    exact ⟨(mem_interior_strip_iff.1 h).2.trans_eq' (by simp [C, i]), hr.2.2⟩
  obtain ⟨hU, hCR⟩ := S.holomorphic_of_equation hp hp' hq hδ.1 hz ξ (by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hpart (hzero i),
      ae_restrict_mem (isOpen_openMergeRegion t₀ S.radius).measurableSet] with x h hx
    obtain ⟨hxm, -⟩ := openMergeRegion_spec hx
    refine h (M.mem_target ⟨hpart hx, (hm.part x hxm).1⟩) ?_
    rw [(hm.one x hxm).1]
    exact one_ne_zero)
  have hsm := hval _ hr
  have hUx : S.value δ q (Complex.equivRealProdCLM (C.toFun (param e a))) *
      Complex.exp (scalarEquiv (CR.rep ξ (Complex.equivRealProdCLM (C.toFun (param e a))))) =
        H.endChart (S.splitCurve δ z.2 (param e a)) := by rw [hsm.2.1, hpr _ hr]
  refine M.toCurveModel.equation_param_of_reading (Q := J z.1.1) (c := H.endChart)
    (U := fun x => S.value δ q x * Complex.exp (scalarEquiv (CR.rep ξ x)))
    (H.endChart.mem_maximalAtlas_of_contMDiffOn (contMDiffOn_endChart H.1).1
      (contMDiffOn_endChart H.1).2) he ha ht hr.1 z.1.2 ?_
    (hU.contDiffAt ((isOpen_openMergeRegion t₀ S.radius).mem_nhds hx))
    (hUx ▸ H.endChart.map_source hsm.1) fun w => ?_
  · filter_upwards [(S.isOpen_disc q).mem_nhds hr] with r hr
    rw [S.splitCurve_of_mem δ z.2 hq hr, hpr r hr]
  · simp only [ContinuousLinearEquiv.symm_apply_apply]
    have hF : wirtingerBar (chartModel M.data M.disc M.scale i z.1.2)
        (C.toFun (param e a)) = 0 := by
      have := hm.undeformed _ hr.2 _ hz.2
      rwa [ContinuousLinearEquiv.symm_apply_apply] at this
    have hs : ((chartModel M.data M.disc M.scale i z.1.2) (C.toFun (param e a))).re ∈
        Icc (0 : ℝ) 1 := by
      rw [M.model_coord z.1.2 hr.1]
      exact Ioo_subset_Icc_self (hre _ hint)
    have hV : H.endChart.symm (H.endChart (S.splitCurve δ z.2 (param e a))) ∈ V :=
      M.east_spec.2.2.2.1 _ (by rw [H.endChart.left_inv hsm.1]; exact hsm.1) (by
        rw [H.endChart.left_inv hsm.1, hsm.2.1]
        exact hsm.2.2)
    rw [pulledStructure_of_wirtingerBar_eq_zero hF, hCR _ hx, hUx,
      chartCoeff_endChart_of_split (M.split _ hz.1) hs (H.endChart.map_source hsm.1) hV]
    simp [C, i]

/-- **The equation of a zero.**  For small offsets and readings and a regular deformation that
keeps the interior inside the strip, where all equations with the offsets hold the map solves the
equation of a twisted curve. -/
theorem solvesAt_splitCurve (hE : E ⊆ (𝓡∂ 2).boundary X) (hfin : E.Finite) {r : ℝ}
    (hr : M.IsChangeRadius r) (hd : d < r) (hδ : S.IsSmallOffset δ)
    (hreg : M.data.IsRegular z.1.2) (q : X) :
    SolvesAt H M.data (J z.1.1) z.1.2 (S.splitCurve δ z.2) q := by
  have : T2Space X := BorderedRiemannSurface.toT2Space
  by_cases hdisc : ∃ q' ∈ S.level, q ∈ S.disc q'
  · obtain ⟨q', hq', hq⟩ := hdisc
    exact S.solvesAt_of_mem hv hbd hp hp' hz hre hη hzero hE (hd.trans_le hr.le_radius) hδ hq' hq
  push Not at hdisc
  by_cases hnb : q ∈ (𝓡∂ 2).boundary X
  · intro e he a ha ht hpe
    refine absurd ((coord_im_eq_zero_iff he (param_mem_source e ⟨ha.le, ht⟩)).2 (hpe ▸ hnb)) ?_
    rw [coord_param e ⟨ha.le, ht⟩]
    exact ha.ne'
  obtain ⟨j, hj, hψ⟩ := M.exists_psi_ne_zero fun h => hnb (hv.subset_boundary h)
  set C := M.cover.chart j
  set R : Set X := ⋃ q ∈ S.level, S.rim q
  have hR : IsClosed R := (hfin.subset fun q (hq : q ∈ S.level) => hq.1).isClosed_biUnion
    fun q hq => (S.rim_spec hq).1
  have hqR : q ∉ R := by
    intro h
    obtain ⟨q', hq', hqr⟩ := mem_iUnion₂.1 h
    exact hdisc q' hq' ((S.rim_spec hq').2 hqr)
  have hrim : ∀ r ∉ R, ∀ q ∈ S.level, r ∉ S.rim q := fun r hr q hq hrq =>
    hr (mem_iUnion₂.2 ⟨q, hq, hrq⟩)
  set O : Set (ℝ × ℝ) := M.weightPart j ∩ chartPoint C ⁻¹' Rᶜ
  have hO : IsOpen O := (C.continuousOn_invFun.comp
    Complex.equivRealProdCLM.symm.continuous.continuousOn fun x hx =>
      M.mem_target (M.of_mem_offEast hx.1).1).isOpen_inter_preimage (M.isOpen_weightPart j)
        hR.isOpen_compl
  refine SolvesAt.congr_of_eventuallyEq (f := M.curve z.2) ?_ ?_
  · refine M.solvesAt_curve hv hbd hp hp' hr hd hz hreg hre hη hO inter_subset_left ?_ hj
      ⟨M.mem_weightPart_coord hj hnb (fun h => hnb (hE h)) hψ, ?_⟩
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (fun x hx => (M.of_mem_offEast hx.1.1).1.1) (hzero j),
        ae_restrict_mem hO.measurableSet] with x h hx
      have := h (M.mem_target (M.of_mem_offEast hx.1.1).1) hx.1.2
      simpa only [TR.jetExpr, zero, S.term_eq_zero_of_notMem_rim δ (M.of_mem_offEast hx.1.1).1.1
        (hrim _ hx.2), map_zero, add_zero] using this
    · show chartPoint C _ ∈ Rᶜ
      rwa [M.chartPoint_coord hj]
  · filter_upwards [hR.isOpen_compl.mem_nhds hqR] with r hr
    exact S.splitCurve_of_notMem_rim δ z.2 (hrim r hr)

end BorderedFloer.Isotopy.East.LevelSplit
