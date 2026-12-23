/-
The equation of twisted curves near two merging sheets as a smooth map.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleEquation
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoublePair
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.ZeroCriterion

/-!
# The equation of twisted curves near two merging sheets

For small `p, q` of all signs the equation of a model of twisted curves changes in the charts of
two merging discs by the terms of the pair.  The changed equation is smooth up to `p = q = 0`, where
it is that of the model; as the terms vanish where charts overlap, its zeros are found chart by
chart.

## Main results

* `BorderedFloer.Isotopy.East.DoublePair.exists_doubleMap`: the changed equation.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy.East.DoublePair

open Strips Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (D : DoublePair M t₀)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [BorderedRiemannSurface X] [CompactSpace X] [FiniteDimensional ℝ P]

/-- **The changed equation.**  With the frames of values of a reference there is a map, smooth in
small `p, q` of all signs, the parameters and the families, equal to the equation of the model at
`p = q = 0` and with the same values, which vanishes near the reference exactly when in every chart
the equation with the term of the pair does almost everywhere where the cut-off is not zero. -/
theorem exists_doubleMap (hv : IsStripMap v Pm Pp)
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
    (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ) :
    ∀ η₀ : Fin M.cover.size → TR.StripSections 1 p,
      (∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c) →
      ∀ K : Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ),
      ∀ hK : M.cover.IsFibreStructure (M.cover.frameChange M.centre) K,
      (∀ i, ∀ q ∈ (M.cover.chart i).source, q ∈ tsupport (M.cover.psi i) → q ∉ E →
        M.lead i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))
          (M.base, M.cover.patch (M.cover.frameChange M.centre) η₀ i q) = K i q) →
      ∃ ε > (0 : ℝ), ∃ Φ : (ℝ × ℝ) × ((P × M.data.Parameter) ×
          (Fin M.cover.size → TR.StripSections 1 p)) →
          (Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)),
        ContDiffOn ℝ ∞ Φ (ball 0 ε ×ˢ
          gluedDomain (M.cover.reading hv (M.isFrame hbd hv)) M.domain (fun _ => M.radius)) ∧
        (∀ z, Φ (0, z) = gluedMap (M.cover.reading hv (M.isFrame hbd hv))
          (M.cover.gluing hv (SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK))
          M.lead M.zero z) ∧
        (∀ s z, Φ (s, z) ∈ (M.cover.system hv
          (SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK)).values p) ∧
        ∀ᶠ z in 𝓝 (M.base, η₀),
          z ∈ gluedDomain (M.cover.reading hv (M.isFrame hbd hv)) M.domain (fun _ => M.radius) ∧
          ∀ s ∈ ball (0 : ℝ × ℝ) ε, (Φ (s, z) = 0 ↔
            ∀ i, ∀ᵐ x ∂volume.restrict strip, toC x ∈ (M.cover.chart i).target →
              M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 →
              TR.jetExpr (M.lead i) (M.zero i) x
                  (z.1, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p z.2 i) x) +
                scalarEquiv.symm (D.chartTerm s z.2 i x) = 0) := by
  classical
  have hcrit := M.eventually_combineValue_eq_zero_iff (p := p) hv hbd hp hp' hδ hc
  refine fun η₀ hη₀ K hK hKeq => ⟨D.cut.rIn / 8, by linarith [D.cut.rIn_pos], ?_⟩
  set r := M.cover.reading hv (M.isFrame hbd hv)
  set hL' := SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK
  choose F hF hF0 hFv using D.exists_sheetMap (p := p) hp hp'
  let T : (ℝ × ℝ) × ((P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)) →
      (Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)) := fun c j =>
    ∑ l, if D.chart l = j then F l (c.1, c.2.2 (D.chart true), c.2.2 (D.chart false)) else 0
  refine ⟨fun c => combineValue (M.cover.gluing hv hL') p
    (fun j => TR.stripMap (M.lead j) (M.zero j) (readAt r j c.2) + T c j),
    ?_, fun z => ?_, fun s z => combineValue_mem_values hp' (M.cover.isProduct_glue hv hL') _, ?_⟩
  · refine (combineValue (M.cover.gluing hv hL') p).contDiff.comp_contDiffOn
      (contDiffOn_pi.2 fun j => ContDiffOn.add ?_ (ContDiffOn.sum fun l _ => ?_))
    · have hr : ContDiff ℝ ∞ (readAt (p := p) (Q := P × M.data.Parameter) r j) :=
        ContinuousLinearMap.contDiff
          (E := (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p))
          (F := (P × M.data.Parameter) × TR.StripSections 1 p) _
      exact ((M.isSmoothStripCoeff j).contDiffOn_stripMap hp hp').comp
        (hr.comp contDiff_snd).contDiffOn fun c hc => hc.2.2 j
    split_ifs
    · exact (hF l).comp (contDiff_fst.prodMk (((contDiff_apply ℝ _ (D.chart true)).comp
        (contDiff_snd.comp contDiff_snd)).prodMk ((contDiff_apply ℝ _ (D.chart false)).comp
          (contDiff_snd.comp contDiff_snd)))).contDiffOn fun c hc => ⟨hc.1, trivial⟩
    · exact contDiffOn_const
  · exact congrArg (combineValue (M.cover.gluing hv hL') p)
      (funext fun j => by simp [T, hF0])
  · refine (hcrit η₀ hη₀ K hK hKeq).mono fun z hz' => ⟨hz'.1, fun s hs => ?_⟩
    have hz := hz'.1
    have hzero := hz'.2
    let f := fun (i : Fin M.cover.size) (x : ℝ × ℝ) =>
      TR.jetExpr (M.lead i) (M.zero i) x (z.1, CR.jet (combine r p z.2 i) x) +
        scalarEquiv.symm (D.chartTerm s z.2 i x)
    have hT : ∀ i, T (s, z) i =ᵐ[volume.restrict strip]
        fun x => scalarEquiv.symm (D.chartTerm s z.2 i x) := fun i => by
      simp only [T, Strips.East.DoublePair.chartTerm, Fintype.sum_bool, map_add]
      refine (Lp.coeFn_add _ _).trans (EventuallyEq.add ?_ ?_) <;>
      · split_ifs
        · exact hFv _ s hs z.2
        · simp only [map_zero]
          exact Lp.coeFn_zero (Fin 1 → ℂ) p (volume.restrict strip)
    have hA : ∀ i, (TR.stripMap (M.lead i) (M.zero i) (readAt r i z) + T (s, z) i :
        Lp (Fin 1 → ℂ) p (volume.restrict strip)) =ᵐ[volume.restrict strip] f i := fun i =>
      (Lp.coeFn_add _ _).trans (EventuallyEq.add
        ((M.isSmoothStripCoeff i).stripMap_ae hp hp' (hz.2 i)) (hT i))
    have hB : ∀ i j, i ≠ j → ∀ x, toC x ∈ (M.cover.chart i).target →
        M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 →
        M.cover.psi j (chartPoint (M.cover.chart i) x) ≠ 0 →
        f i x = TR.jetExpr (M.lead i) (M.zero i) x (z.1, CR.jet (combine r p z.2 i) x) :=
      fun i j hij x hxt _ hψj => by
        have h0 : D.chartTerm s z.2 i x = 0 := D.chartTerm_eq_zero (p := p) s z.2 hij hxt hψj
        exact (congrArg (fun w : ℂ => TR.jetExpr (M.lead i) (M.zero i) x
          (z.1, CR.jet (combine r p z.2 i) x) + scalarEquiv.symm w) h0).trans (by simp)
    have hz0 := hzero (fun j => TR.stripMap (M.lead j) (M.zero j) (readAt r j z) + T (s, z) j) f
      hA hB
    exact hz0

end BorderedFloer.Isotopy.East.DoublePair
