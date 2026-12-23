/-
Zeros of the equations of a model as perturbations of its twisted curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ZeroPerturbation
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.WeakEquation

/-!
# Zeros of a model as perturbations

Parameters and families at which the equations of a model hold, tending to the reference and to a
family of the curve, have maps that form a perturbation of the curve: these are continuous, have
the punctures and the boundary conditions, what the twist makes of them solves the equation on the
deformed sources, and near east infinity they are the curve times the exponential of something
small.

## Main definitions

* `BorderedFloer.Isotopy.CurveModel.SolvesEquations`: the equations of the charts hold.

## Main results

* `BorderedFloer.Isotopy.CurveModel.solvesAt_curve`: where the equation of a chart holds the map
  solves that of a curve.
* `BorderedFloer.Isotopy.CurveModel.solvesAt_of_solvesEquations`: zeros solve it everywhere.
* `BorderedFloer.Isotopy.CurveModel.exists_isPerturbation`: converging zeros are perturbations.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover
open StableMappingClass.Moduli BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Isotopy.CurveModel

open Strips

open Linear EuclideanHalfSpace DiscBranchedCover

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)
  [BorderedRiemannSurface X] [CompactSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/-- In every chart the equation holds almost everywhere where the cut-off function is not
zero. -/
def SolvesEquations
    (z : (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)) : Prop :=
  ∀ i, ∀ᵐ x ∂volume.restrict strip, toC x ∈ (M.cover.chart i).target →
    M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 →
    TR.jetExpr (M.lead i) (M.zero i) x
      (z.1, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p z.2 i) x) = 0

/-- **Where a zero solves the equation of a curve.**  For readings below a change radius and a
regular parameter with a projection over the strip, where on an open part under a chart the
equation of a family holds the map of the family solves the equation of a twisted curve on the
deformed source. -/
theorem solvesAt_curve (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {z : (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)}
    (hz : z.1 ∈ M.domain) (hreg : M.data.IsRegular z.1.2)
    (hre : ∀ q ∉ (𝓡∂ 2).boundary X, (M.data.deform z.1.2 q).re ∈ Ioo (0 : ℝ) 1)
    (hη : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p z.2 i) x‖ ≤ c)
    {i : Fin M.cover.size} {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOi : O ⊆ M.weightPart i)
    (heq : ∀ᵐ x ∂volume.restrict O, TR.jetExpr (M.lead i) (M.zero i) x
      (z.1, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p z.2 i) x) = 0)
    {q : X} (hq : q ∈ (M.cover.chart i).source)
    (hqO : Complex.equivRealProdCLM ((M.cover.chart i).toFun q) ∈ O) :
    SolvesAt H M.data (J z.1.1) z.1.2 (M.curve z.2) q := by
  have hcurve := fun x hx => M.readingChart_curve_eq hv hbd hp' hδ hc hη i (x := x) (hOi hx)
  refine M.solvesAt_of_section_equation hp hp' hz hreg _ hO (fun x hx => (hOi hx).1)
    (fun x hx => (hcurve x hx).1) (fun x hx => hre _ (M.chartPoint_notMem_boundary hv (hOi hx).1))
    (fun x _ => ((hη i x).trans_lt hc).trans_le hδ.le_radius) heq hq hqO ?_
  have hcont : ContinuousAt (fun r => Complex.equivRealProdCLM ((M.cover.chart i).toFun r)) q :=
    Complex.equivRealProdCLM.continuous.continuousAt.comp
      ((M.cover.chart i).continuousOn_toFun.continuousAt
        ((M.cover.chart i).open_source.mem_nhds hq))
  filter_upwards [(M.cover.chart i).open_source.mem_nhds hq, hcont.eventually (hO.mem_nhds hqO)]
    with r hr hrO
  have h := (hcurve _ hrO).2
  rwa [M.chartPoint_coord hr] at h

/-- **Zeros solve the equation of a curve.**  For readings below a change radius and a regular
parameter with a projection over the strip, the map of a zero solves the equation of a twisted
curve on the deformed source. -/
theorem solvesAt_of_solvesEquations (hE : E ⊆ (𝓡∂ 2).boundary X) (hp : 2 < p) (hp' : p ≠ ⊤)
    {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {z : (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)}
    (hz : z.1 ∈ M.domain) (hreg : M.data.IsRegular z.1.2)
    (hre : ∀ q ∉ (𝓡∂ 2).boundary X, (M.data.deform z.1.2 q).re ∈ Ioo (0 : ℝ) 1)
    (hη : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p z.2 i) x‖ ≤ c)
    (hzero : M.SolvesEquations hv hbd z) (q : X) :
    SolvesAt H M.data (J z.1.1) z.1.2 (M.curve z.2) q := by
  by_cases hnb : q ∈ (𝓡∂ 2).boundary X
  · intro e he a ha ht hpe
    refine absurd ((coord_im_eq_zero_iff he (param_mem_source e ⟨ha.le, ht⟩)).2 (hpe ▸ hnb)) ?_
    rw [coord_param e ⟨ha.le, ht⟩]
    exact ha.ne'
  obtain ⟨i, hi, hψ⟩ := M.exists_psi_ne_zero fun h => hnb (hv.subset_boundary h)
  refine M.solvesAt_curve hv hbd hp hp' hδ hc hz hreg hre hη (M.isOpen_weightPart i) Subset.rfl ?_
    hi (M.mem_weightPart_coord hi hnb (fun h => hnb (hE h)) hψ)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (fun x hx => (M.of_mem_offEast hx.1).1.1) (hzero i),
    ae_restrict_mem (M.isOpen_weightPart i).measurableSet] with x h hx
  exact h (M.mem_target (M.of_mem_offEast hx.1).1) hx.2

/-- **Converging zeros are perturbations** of the curve, near east infinity the curve times the
exponential of something small. -/
theorem exists_isPerturbation (hE : E ⊆ (𝓡∂ 2).boundary X) (hdisj : Disjoint (Pm ∪ Pp) E)
    (hV : V ∈ 𝓝 H.puncture) (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ} (hδ : M.IsChangeRadius δ)
    (hc : c < δ) {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u)
    (z : ℕ → (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p))
    (hmem : ∀ᶠ n in atTop, (z n).1.1 ∈ U₀)
    (hz : Tendsto (fun n => ((z n).1.2, (z n).2)) atTop (𝓝 (0, η₀)))
    (hJ : Tendsto (fun n => J (z n).1.1) atTop (𝓝 (J p₀)))
    (hzero : ∀ n, M.SolvesEquations hv hbd (z n)) :
        ∃ N, IsPerturbation H M.data V (J p₀) u Pm Pp (fun _ => E)
            (fun n => J (z (n + N)).1.1) (fun n => (z (n + N)).1.2)
            (fun n => M.curve (z (n + N)).2) ∧
          IsExpNear H.toAnalyticBorderedDiagram E u (fun n => M.curve (z (n + N)).2) := by
  obtain ⟨c', hc', hc'δ⟩ := exists_between (max_lt hc hδ.pos)
  have hlim : Tendsto (fun n => (z n).2) atTop (𝓝 η₀) := (continuous_snd.tendsto _).comp hz
  have hb : Tendsto (fun n => (z n).1.2) atTop (𝓝 0) := (continuous_fst.tendsto _).comp hz
  have hdom : ∀ᶠ n in atTop, (z n).1 ∈ M.domain :=
    hmem.and (hb.eventually (M.isOpen_params.2.2.1.mem_nhds M.isOpen_params.2.2.2))
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hlim.eventually (M.eventually_rep_le hv hbd hp hp' (le_max_right c 0) hc'
        fun i x => (hη₀ i x).trans (le_max_left c 0))).and
      (hdom.and
        (hb.eventually (M.data.eventually_regular.and
          (M.data.eventually_re_deform_mem_Ioo hv)))))
  replace hN := fun n => hN (n + N) (Nat.le_add_left N n)
  have hle : ∀ n i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv))
      p (z (n + N)).2 i) x‖ ≤ c' := fun n i x => (hN n).1 i x
  have hshift : Tendsto (fun n => n + N) atTop atTop := tendsto_add_atTop_nat N
  have hη₀' : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c' :=
    fun i x => ((hη₀ i x).trans (le_max_left c 0)).trans hc'.le
  refine ⟨N, {
    toIsPerturbationFamily := M.isPerturbationFamily_curve hv hbd hE hV hp hp' hδ hc'δ hη₀' hu
      (fun n => (hN n).2.1.1) hle (hz.comp hshift) (hJ.comp hshift)
    solvesAt := fun n => M.solvesAt_of_solvesEquations hv hbd hE hp hp' hδ hc'δ (hN n).2.1
      (hN n).2.2.1 (hN n).2.2.2 (hle n) (hzero _) }, ?_⟩
  exact M.isExpNear_curve hv hbd hdisj hp hp' hδ hc'δ hη₀' hu (hlim.comp hshift) hle

end BorderedFloer.Isotopy.CurveModel
