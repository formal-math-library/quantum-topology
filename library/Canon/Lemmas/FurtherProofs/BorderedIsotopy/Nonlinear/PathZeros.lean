/-
Zeros of the glued equation of a path of structures near a twisted curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PathZeros
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.StructureZeros
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.ZeroCriterion

/-!
# Zeros of the equation of a path

All split structures are values of one smooth family, so the criterion for the zeros of a model
near a twisted curve holds for the coefficients of their paths; these depend continuously on the
structure.  So near the path of the model, the reference parameter and a small family the glued
equation of a structure vanishes exactly when the equations of its path hold in the charts.

## Main results

* `BorderedFloer.Isotopy.CurveModel.continuousWithinAt_pathLead`: the coefficient is continuous in
  the structure, the point, the parameter and the value.
* `BorderedFloer.Isotopy.CurveModel.eventually_gluedMap_path_eq_zero_iff`: the criterion for
  structures.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Isotopy.CurveModel

open Strips Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  [BorderedRiemannSurface X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

omit [CompactSpace X] [BorderedRiemannSurface X] in
/-- The leading coefficient is continuous in the structure, the point, the parameter and the
value. -/
theorem continuousWithinAt_pathLead (i : Fin M.cover.size) (K₀ : H.structuresSplitOver V)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ strip) {y₀ : M.data.Parameter × (Fin 1 → ℂ)}
    (hy₀ : y₀ ∈ M.params ×ˢ ball (0 : Fin 1 → ℂ) M.radius) :
    ContinuousWithinAt
      (fun a : H.structuresSplitOver V × (ℝ × ℝ) × (M.data.Parameter × (Fin 1 → ℂ)) =>
        M.pathLead a.1.1 i a.2.1 a.2.2)
      (univ ×ˢ strip ×ˢ (M.params ×ˢ ball (0 : Fin 1 → ℂ) M.radius)) (K₀, x₀, y₀) := by
  have hF := M.isContinuousStripFamily_path (𝒥 := H.structuresSplitOver V) continuous_subtype_val
    contDiffOn_coefficients_structure
  let S : Set (M.data.Parameter × (Fin 1 → ℂ)) := M.params ×ˢ ball (0 : Fin 1 → ℂ) M.radius
  have hS : IsOpen S := M.isOpen_params.2.2.1.prod isOpen_ball
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hS.mem_nhds hy₀)
  have hc : ContinuousWithinAt
      (fun q : (ℝ × ℝ) × (M.data.Parameter × (Fin 1 → ℂ)) => M.pathLead K₀.1 i q.1 q.2)
      (strip ×ˢ S) (x₀, y₀) :=
    (hF.smooth K₀ (mem_univ _) i).contDiffOn_lead.continuousOn _ ⟨hx₀, hy₀⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 := hF.tendsto K₀ (mem_univ _) i _ hsub (isCompact_closedBall _ _) (ε / 2) (half_pos hε)
  have h2 := Metric.tendsto_nhds.1 hc (ε / 2) (half_pos hε)
  have hsnd : Tendsto Prod.snd
      (𝓝[(univ : Set (H.structuresSplitOver V)) ×ˢ strip ×ˢ S] (K₀, x₀, y₀))
      (𝓝[strip ×ˢ S] (x₀, y₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun a ha => ha.2⟩
  filter_upwards [hsnd.eventually h2, nhdsWithin_le_nhds
    ((continuous_fst.tendsto _).eventually h1), eventually_mem_nhdsWithin, nhdsWithin_le_nhds
    (((continuous_snd.comp continuous_snd).tendsto (K₀, x₀, y₀)).eventually
      (closedBall_mem_nhds y₀ hr))] with a ha2 ha1 ham har
  have e := (ha1 a.2.1 ham.2.1 a.2.2 har).1
  rw [← dist_eq_norm] at e
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- **The zeros of structures near the reference.**  With the values glued by the frames of fibre
structures that are the leading coefficients of the reference, for structures, parameters and
families near that of the model, the reference and a small family the glued equation of the
structure vanishes exactly when the equations of its path hold in the charts. -/
theorem eventually_gluedMap_path_eq_zero_iff (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ}
    (hδ : M.IsChangeRadius δ) (hc : c < δ) {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    {K₀ : Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hK : M.cover.IsFibreStructure (M.cover.frameChange M.centre) K₀)
    (hKeq : ∀ i, ∀ q ∈ (M.cover.chart i).source, q ∈ tsupport (M.cover.psi i) → q ∉ E →
      M.lead i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))
        (M.base, M.cover.patch (M.cover.frameChange M.centre) η₀ i q) = K₀ i q) :
    ∀ᶠ a : H.structuresSplitOver V ×
        (M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p)) in
        𝓝 (⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩, ((0 : M.data.Parameter), η₀)),
      gluedMap (M.cover.reading hv (M.isFrame hbd hv))
          (M.cover.gluing hv (SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK))
          (M.pathLead a.1.1) (M.pathZero a.1.1) a.2 = 0 ↔
        M.SolvesPathEquations hv hbd a.1.1 a.2 := by
  classical
  obtain ⟨c', hcc', hc'⟩ := exists_between (max_lt hc hδ.pos)
  rw [max_lt_iff] at hcc'
  let hL := M.isFrame hbd hv
  let J₀ : H.structuresSplitOver V := ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩
  let val := fun (j : Fin M.cover.size)
      (z : M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p)) =>
    TR.stripEval hp hp' (readAt (M.cover.reading hv hL) j z).2
  have hval : ∀ j, Continuous (val j) := fun j =>
    (TR.stripEval hp hp').continuous.comp
      (continuous_snd.comp (readAt (M.cover.reading hv hL) j).continuous)
  have hsmall : ∀ᶠ z in 𝓝 ((0 : M.data.Parameter), η₀), ∀ j, ‖val j z‖ ≤ c' := by
    refine eventually_all.2 fun j => ((hval j).norm.continuousAt.eventually
      (eventually_le_nhds (lt_of_le_of_lt ?_ (max_lt hcc'.1 hcc'.2))))
    exact (BoundedContinuousFunction.norm_le (le_max_right _ _)).2 fun x =>
      (TR.stripEval_apply hp hp' _ x).symm ▸ (hη₀ j _).trans (le_max_left _ _)
  have hclose : ∀ i j, i ≠ j → ∀ᶠ a : H.structuresSplitOver V ×
      (M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p)) in 𝓝 (J₀, (0, η₀)),
      ∀ q ∈ tsupport (M.cover.psi i) ∩ tsupport (M.cover.psi j),
        ‖(M.cover.valueFrame (M.cover.frameChange M.centre) K₀ i j q).comp
            (((M.cover.changeDeriv j i q).re • ContinuousLinearMap.id ℝ (Fin 1 → ℂ) -
              (M.cover.changeDeriv j i q).im •
                M.pathLead a.1.1 j (Complex.equivRealProdCLM ((M.cover.chart j).toFun q))
                  (a.2.1, M.cover.patch (M.cover.frameChange M.centre) a.2.2 j q)).comp
              (M.cover.frameChange M.centre j i q)) -
          ContinuousLinearMap.id ℝ (Fin 1 → ℂ)‖ ≤ 1 / 2 := fun i j hij => by
    let O := tsupport (M.cover.psi i) ∩ tsupport (M.cover.psi j)
    have hO : ∀ q ∈ O, q ∈ ((M.cover.chart i).source ∩ (M.cover.chart j).source) \ E :=
      fun q hq => M.overlap_mem hij hq.1 hq.2
    have hpatch : ∀ z (q : O), val j z (Complex.equivRealProdCLM ((M.cover.chart j).toFun q.1)) =
        M.cover.patch (M.cover.frameChange M.centre) z.2 j q.1 := fun z q => by
      rw [TR.stripEval_apply, TR.stripClamp_of_mem (M.coord_mem (hO q.1 q.2).1.2).1,
        readAt_apply]
      exact M.patch_eq_rep hv hp' hL z.2 (hO q.1 q.2).1.2 q.2.2
    have hco : Continuous fun q : O => Complex.equivRealProdCLM ((M.cover.chart j).toFun q.1) :=
      Complex.equivRealProdCLM.continuous.comp ((M.cover.chart j).continuousOn_toFun.comp_continuous
        continuous_subtype_val fun q => (hO q.1 q.2).1.2)
    have key := M.cover.eventually_norm_valueFrame_change_le hv hL hK hij hO (θ₀ := (J₀, (0, η₀)))
      (a := fun (a : H.structuresSplitOver V ×
          (M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p))) q =>
        M.pathLead a.1.1 j (Complex.equivRealProdCLM ((M.cover.chart j).toFun q))
          (a.2.1, M.cover.patch (M.cover.frameChange M.centre) a.2.2 j q))
    have hbase : ∀ q ∈ O, M.pathLead J₀.1 j (Complex.equivRealProdCLM ((M.cover.chart j).toFun q))
        ((0 : M.data.Parameter), M.cover.patch (M.cover.frameChange M.centre) η₀ j q) =
          K₀ j q := fun q hq => by
      have e := hKeq j q (hO q hq).1.2 hq.2 (hO q hq).2
      rw [M.lead_eq_pathLead j] at e
      exact e
    refine (key (fun q => ?_) hbase).mono fun a h q hq => by
      beta_reduce at h
      exact h q hq
    have hw : ContinuousAt (fun w : (H.structuresSplitOver V ×
        (M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p))) × O =>
          val j w.1.2 (Complex.equivRealProdCLM ((M.cover.chart j).toFun w.2.1)))
        ((J₀, (0, η₀)), q) :=
      (continuous_eval.comp (((hval j).comp (continuous_snd.comp continuous_fst)).prodMk
        (hco.comp continuous_snd))).continuousAt
    let x₀ := Complex.equivRealProdCLM ((M.cover.chart j).toFun q.1)
    have hv0 : val j (0, η₀) x₀ ∈ ball (0 : Fin 1 → ℂ) M.radius := by
      rw [mem_ball_zero_iff, TR.stripEval_apply]
      exact (hη₀ j _).trans_lt (hc.trans_le hδ.le_radius)
    refine ContinuousAt.congr (f := fun w : (H.structuresSplitOver V ×
        (M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p))) × O =>
      M.pathLead w.1.1.1 j (Complex.equivRealProdCLM ((M.cover.chart j).toFun w.2.1))
        (w.1.2.1, val j w.1.2 (Complex.equivRealProdCLM ((M.cover.chart j).toFun w.2.1)))) ?_
      (Eventually.of_forall fun w => congrArg (fun y => M.pathLead w.1.1.1 j
        (Complex.equivRealProdCLM ((M.cover.chart j).toFun w.2.1)) (w.1.2.1, y))
          (hpatch w.1.2 w.2))
    have hG : Tendsto (fun w : (H.structuresSplitOver V ×
        (M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p))) × O =>
          (w.1.1, Complex.equivRealProdCLM ((M.cover.chart j).toFun w.2.1),
            (w.1.2.1, val j w.1.2 (Complex.equivRealProdCLM ((M.cover.chart j).toFun w.2.1)))))
        (𝓝 ((J₀, (0, η₀)), q))
        (𝓝[univ ×ˢ strip ×ˢ (M.params ×ˢ ball (0 : Fin 1 → ℂ) M.radius)]
          (J₀, x₀, ((0 : M.data.Parameter), val j (0, η₀) x₀))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((continuous_fst.comp continuous_fst).tendsto _).prodMk_nhds
        (((hco.comp continuous_snd).tendsto _).prodMk_nhds
          (((continuous_fst.comp (continuous_snd.comp continuous_fst)).tendsto _).prodMk_nhds
            hw.tendsto)), ?_⟩
      filter_upwards [(continuous_fst.comp (continuous_snd.comp continuous_fst)).continuousAt
        |>.eventually_mem (M.isOpen_params.2.2.1.mem_nhds M.isOpen_params.2.2.2),
        hw.eventually_mem (isOpen_ball.mem_nhds hv0)] with w h2 h3
      exact ⟨mem_univ _, (M.coord_mem (hO w.2.1 w.2.2).1.2).1, h2, h3⟩
    have hF := (M.continuousWithinAt_pathLead j J₀ (M.coord_mem (hO q.1 q.2).1.2).1
      (y₀ := ((0 : M.data.Parameter), val j (0, η₀) x₀))
      ⟨M.isOpen_params.2.2.2, hv0⟩).tendsto.comp hG
    simp only [Function.comp_def] at hF
    exact hF
  have hb : ∀ᶠ b in 𝓝 (0 : M.data.Parameter), b ∈ M.params ∧ M.data.IsRegular b ∧
      ∀ q ∉ Pm ∪ Pp, (M.data.deform b q).re ∈ Icc (0 : ℝ) 1 :=
    (M.isOpen_params.2.2.1.eventually_mem M.isOpen_params.2.2.2).and
      (M.data.eventually_regular.and (M.data.eventually_re_deform_mem hv))
  obtain ⟨Q, _, _, Jt, U, q₀, hU, hq₀, hJ0, hsplit, hsm, hall⟩ := exists_family_of_structures J₀
  let M' := M.withFamily hsm hU hq₀ hsplit
  have hδ' : M'.IsChangeRadius δ := ⟨hδ.pos, hδ.le_radius, hδ.point_change⟩
  filter_upwards [(continuous_snd.tendsto (J₀, ((0 : M.data.Parameter), η₀))).eventually
      (((continuous_fst.tendsto _).eventually hb).and hsmall),
    eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_all.2 fun hij : i ≠ j => hclose i j hij] with a ⟨⟨hbp, hreg, hre⟩, hsm'⟩ hcl
  have hη : ∀ i x, ‖CR.rep (combine (M.cover.reading hv hL) p a.2.2 i) x‖ ≤ c' :=
    fun i x => (TR.norm_rep_le_stripEval hp hp' _ x).trans (hsm' i)
  obtain ⟨q, hq, hqK⟩ := hall a.1
  have hlead : ∀ (i : Fin M.cover.size) (x : ℝ × ℝ) (w : Fin 1 → ℂ),
      M'.lead i x ((q, a.2.1), w) = M.pathLead a.1.1 i x (a.2.1, w) ∧
        M'.zero i x ((q, a.2.1), w) = M.pathZero a.1.1 i x (a.2.1, w) := fun i x w => by
    obtain ⟨h1, h2⟩ := M.pathLead_withFamily hsm hU hq₀ hsplit hJ0 a.1.1 i
    refine ⟨(congrFun (congrFun (M'.lead_eq_pathLead i) x) ((q, a.2.1), w)).trans ?_,
      (congrFun (congrFun (M'.zero_eq_pathZero i) x) ((q, a.2.1), w)).trans ?_⟩
    · show M'.pathLead (Jt q) i x (a.2.1, w) = _
      rw [hqK]
      exact congrFun (congrFun h1 x) _
    · show M'.pathZero (Jt q) i x (a.2.1, w) = _
      rw [hqK]
      exact congrFun (congrFun h2 x) _
  have hcl' : ∀ i j, i ≠ j → ∀ r ∈ tsupport (M.cover.psi i) ∩ tsupport (M.cover.psi j),
      ‖(M.cover.valueFrame (M.cover.frameChange M.centre) K₀ i j r).comp
          (M'.changeMap j i (q, a.2.1) r
            (M.cover.patch (M.cover.frameChange M.centre) a.2.2 j r)) -
        ContinuousLinearMap.id ℝ (Fin 1 → ℂ)‖ ≤ 1 / 2 := fun i j hij r hr => by
    have h := hcl i j hij r hr
    rw [← (hlead j _ _).1] at h
    exact h
  exact M'.combineValue_eq_zero_iff hv hbd hp' hδ' hc' _
    (SourceCover.isFrame_valueFrame hv hL hK) (q, a.2.1) ⟨hq, hbp⟩ hreg hre a.2.2 hη hcl' _ _
    (fun i => (M.isSmoothStripCoeff_path (contDiffOn_coefficients_structure a.1) i).stripMap_ae hp
      hp' ((mem_gluedDomain_of_bound (U := M.params) (z := a.2) hbp (c := fun _ => c')
        (fun _ => hc'.trans_le hδ.le_radius) hη).2 i))
    fun i j _ x _ _ _ => by simp only [TR.jetExpr, (hlead i x _).1, (hlead i x _).2]; rfl

end BorderedFloer.Isotopy.CurveModel
