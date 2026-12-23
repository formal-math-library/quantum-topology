/-
What gluing reads off a section that stands for a late twisted curve on a part.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenSectionsModel
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.LiftEquation

/-!
# Sections that stand for late twisted curves on parts

Where a section of a model with small readings stands for a late twisted curve on an open part over
which the twist of the curve is that of the model, it solves the equations of the model there.

## Main results

* `BorderedFloer.Isotopy.SolvesAt.congr_twist`: the equation for two twists that agree.
* `BorderedFloer.Isotopy.CurveModel.ae_jetExpr_eq_zero_on_part`: **the equations on a part**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Isotopy

open Strips Linear EuclideanHalfSpace DiscBranchedCover

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {v : X → ℂ} {Pm Pp : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {T : Twist H.1} {cT : IsConnected (H.alphaSet ∪ T.support)ᶜ ∧
    IsConnected ({H.puncture} ∪ H.betaSet ∪ T.support)ᶜ}
  {fT : ∀ a ∈ H.alphaSet, a ∈ T.bot 0 '' H.betaSet → a ∉ T.support}

omit [Fintype ι] in
/-- **The equation for two twists.**  Where two twists agree over an open part of a source, a map
that solves the equation of one of them there solves that of the other. -/
theorem SolvesAt.congr_twist {D : DeformationData v ι κ}
    {K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {b : D.Parameter} {f : X → H.Surface} {q : X}
    (h : SolvesAt ⟨H.1, T, cT, fT⟩ D K b f q) (hv : IsStripMap v Pm Pp) {G : Set X} (hG : IsOpen G)
    (hT : ∀ r ∈ G, r ∉ Pm ∪ Pp → T (D.deform b r) = H.twist (D.deform b r)) (hq : q ∈ G) :
    SolvesAt H D K b f q := by
  by_cases hqP : q ∈ Pm ∪ Pp
  · intro e he z hz ht hzq
    have h1 := (coord_im_eq_zero_iff he (param_mem_source e ⟨hz.le, ht⟩)).2
      (hzq ▸ hv.subset_boundary hqP)
    rw [coord_param e ⟨hz.le, ht⟩] at h1
    exact absurd h1 hz.ne'
  refine Strips.SolvesAt.congr_of_eventuallyEq (H := H.1) h ?_
  filter_upwards [hG.mem_nhds hq, hv.finite.isClosed.isOpen_compl.mem_nhds hqP] with r hr hrP
  exact (congrFun (hT r hr hrP) (f r)).symm

variable [CompactSpace X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {E : Set X} (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
  {K : H.StructureFamily} {x' y' : H.Generator}
  {ρ' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm' Pp' E' : Set X'} {u' : X' → H.Surface}
  {v' : X' → ℂ} {Φ : X → X'}

/-- **The equations on a part.**  Where a section with small readings stands for a curve moved to
an open part over a deformed projection, over which the twist of the curve is that of the model, the
equations of the model for the path of the curve vanish almost everywhere where the cut-off
functions do not. -/
theorem CurveModel.ae_jetExpr_eq_zero_on_part (hp : p ≠ ⊤) (hv : IsStripMap v Pm Pp)
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
    (hE : E.Finite)
    (hK : (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h' : IsSimpleCurve ⟨H.1, T, cT, fT⟩ K x' y' ρ' Pm' Pp' E' u' v') {b : M.data.Parameter}
    (hreg : M.data.IsRegular b) (hb : b ∈ M.params)
    (hadapt : let w := M.data.deform b
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        BorderedRiemannSurface.IsAdapted C (cy := cs) w)
    {G : Set X} (hG : IsOpen G) (hΦ : ContinuousOn Φ G) (hinj : InjOn Φ G)
    (hends : ∀ r ∈ G, (Φ r ∈ Pm' ↔ r ∈ Pm) ∧ (Φ r ∈ Pp' ↔ r ∈ Pp))
    (hside : ∀ r ∈ G, Φ r ∈ (𝓡∂ 2).boundary X' ↔ r ∈ (𝓡∂ 2).boundary X)
    (hvΦ : ∀ r ∈ G, r ∉ Pm ∪ Pp → v' (Φ r) = M.data.deform b r)
    (hT : ∀ r ∈ G, r ∉ Pm ∪ Pp → T (M.data.deform b r) = H.twist (M.data.deform b r))
    (η : Fin M.cover.size → TR.StripSections 1 p)
    (hG' : ∀ r ∈ G, M.curve η r = u' (Φ r))
    (hval : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < M.radius ∧
        M.curve η q = M.point i q (M.cover.patch (M.cover.frameChange M.centre) η i q))
    (i : Fin M.cover.size) :
    ∀ᵐ x ∂volume.restrict strip, toC x ∈ (M.cover.chart i).target →
      M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 →
      chartPoint (M.cover.chart i) x ∈ G →
      TR.jetExpr (M.pathLead K i) (M.pathZero K i) x
        (b, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x) = 0 := by
  refine M.ae_jetExpr_eq_zero_of_solution hv hK hreg hG (f := u' ∘ Φ)
    (fun q hq => (h'.toIsCurveData.solvesAt_of_lift hK hv hreg hadapt hG hΦ hinj hside hvΦ
      hq).congr_twist hv hG hT hq)
    (fun q hqG hq => hvΦ q hqG hq ▸ h'.strip _ fun h =>
      hq (h.imp (hends q hqG).1.1 (hends q hqG).2.1)) hbd hE hb η i fun x hx hxG => ?_
  obtain ⟨hxs, hq, -⟩ := M.of_mem_offEast hx.1
  set q := chartPoint (M.cover.chart i) x
  have hxq : Complex.equivRealProdCLM ((M.cover.chart i).toFun q) = x := by
    rw [(M.chartPoint_mem hxs).2, ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨hlt, hcu⟩ := hval i q hq
  dsimp only
  rw [← hxq, M.patch_eq_rep hv hp (M.isFrame hbd hv) η hq (subset_tsupport _ hx.2)]
  exact ⟨hlt, hcu.symm.trans (hG' q hxG)⟩

end BorderedFloer.Isotopy
