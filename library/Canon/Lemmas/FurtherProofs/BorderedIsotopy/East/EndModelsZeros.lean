/-
The twisted equation through a collision as a smooth map of the offset.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsZeros
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.EndModelsEquation
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.ModelPiece
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.ZeroCriterion

/-!
# The twisted equation through a collision

With the offsets `(0, d)` as a further parameter the equations of a level split of a model of a
twisted curve are one map of the parameters and sections, smooth near `d = 0` and equal there to the
equation of the structure.  Near a reference its zeros are found chart by chart.

## Main definitions

* `BorderedFloer.Isotopy.East.LevelSplit.splitEquation`: the map.

## Main results

* `BorderedFloer.Isotopy.East.LevelSplit.contDiffAt_splitEquation`: smoothness.
* `BorderedFloer.Isotopy.East.LevelSplit.splitEquation_zero`: the map without offset.
* `BorderedFloer.Isotopy.East.LevelSplit.eventually_splitEquation_eq_zero_iff`: its zeros.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy.East.LevelSplit

open Strips Strips.East Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (S : LevelSplit M t₀)

/-- The equation on a strip depends on the coefficients only through its expression. -/
private theorem stripMap_congr {p : ℝ≥0∞} [Fact (1 ≤ p)] {Q Q' : Type} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [NormedAddCommGroup Q'] [NormedSpace ℝ Q'] {a : TR.LeadCoeff 1 Q}
    {b : TR.ZeroCoeff 1 Q} {a' : TR.LeadCoeff 1 Q'} {b' : TR.ZeroCoeff 1 Q'}
    {z : Q × TR.StripSections 1 p} {z' : Q' × TR.StripSections 1 p}
    (h : (fun x => TR.jetExpr a b x (z.1, CR.jet z.2 x)) =
      fun x => TR.jetExpr a' b' x (z'.1, CR.jet z'.2 x)) :
    TR.stripMap a b z = TR.stripMap a' b' z' := by
  unfold TR.stripMap
  revert h
  generalize (fun x => TR.jetExpr a b x (z.1, CR.jet z.2 x)) = f
  rintro rfl
  rfl

variable [BorderedRiemannSurface X] [CompactSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hv : IsStripMap v Pm Pp) (hL : M.cover.IsFrame (M.cover.frameChange M.centre))
  {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
  (hL' : M.cover.IsFrame L') (hp' : p ≠ ⊤)

/-- The equations with the offsets `(0, d)` of a structure as a map of `d`, the parameters and the
sections. -/
def splitEquation (Js : H.structuresSplitOver V)
    (a : ℝ × (M.data.Parameter × (M.cover.system hv hL).sections p)) :
    (M.cover.system hv hL').values p :=
  sectionMap hp' (M.cover.system hv hL) (M.cover.reading hv hL) (M.cover.isProduct_glue hv hL')
    (fun i x z => M.pathLead Js.1 i x (z.1.1, z.2))
    (fun i x z => M.pathZero Js.1 i x (z.1.1, z.2) + scalarEquiv.symm (S.term z.1.2 i x))
    (ContinuousLinearMap.id ℝ (M.data.Parameter × (Fin 2 → ℝ))) ((a.2.1, ![0, a.1]), a.2.2)

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- The coefficients of the map are smooth. -/
theorem isSmoothStripCoeff_split (Js : H.structuresSplitOver V) (i : Fin M.cover.size) :
    TR.IsSmoothStripCoeff (M.params ×ˢ ball (0 : Fin 2 → ℝ) S.innerRadius) M.radius
      (max (M.height + 1) (|t₀| + S.radius + 1)) (fun x z => M.pathLead Js.1 i x (z.1.1, z.2))
      fun x z => M.pathZero Js.1 i x (z.1.1, z.2) + scalarEquiv.symm (S.term z.1.2 i x) :=
  S.isSmoothStripCoeff_term (M.isSmoothStripCoeff_path (contDiffOn_coefficients_structure Js) i) i

/-- No offset is the offset `(0, 0)`. -/
private theorem cons_zero : (![0, (0 : ℝ)] : Fin 2 → ℝ) = 0 := by ext j; fin_cases j <;> rfl

/-- The offsets are smooth in `d`. -/
private theorem contDiff_cons : ContDiff ℝ 1 fun d : ℝ => (![0, d] : Fin 2 → ℝ) :=
  contDiff_pi.2 fun j => by
    fin_cases j <;> simp <;> first | exact contDiff_const | exact contDiff_id

/-- The map seen in the families. -/
theorem coe_splitEquation (Js : H.structuresSplitOver V)
    (a : ℝ × (M.data.Parameter × (M.cover.system hv hL).sections p)) :
    (S.splitEquation hv hL hL' hp' Js a :
        Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)) =
      combineValue (M.cover.gluing hv hL') p fun i =>
        TR.stripMap (fun x z => M.pathLead Js.1 i x (z.1.1, z.2))
          (fun x z => M.pathZero Js.1 i x (z.1.1, z.2) + scalarEquiv.symm (S.term z.1.2 i x))
          (readAt (M.cover.reading hv hL) i
            (((a.2.1, ![0, a.1]) : M.data.Parameter × (Fin 2 → ℝ)), a.2.2.1)) :=
  rfl

/-- **The map is smooth** near the points of the domain of the structure without offset. -/
theorem contDiffAt_splitEquation (hp : 2 < p) (Js : H.structuresSplitOver V)
    {w : M.data.Parameter × (M.cover.system hv hL).sections p}
    (hw : w ∈ M.structureDomain (p := p) hv hL (ContinuousLinearMap.id ℝ M.data.Parameter)) :
    ContDiffAt ℝ 1 (S.splitEquation hv hL hL' hp' Js) (0, w) := by
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  let iG' : NormedAddCommGroup ((M.cover.system hv hL).sections p) := inferInstance
  let iS' : NormedSpace ℝ ((M.cover.system hv hL).sections p) := inferInstance
  set U : Set (M.data.Parameter × (Fin 2 → ℝ)) := M.params ×ˢ ball 0 S.innerRadius
  have hU : (w.1, (![0, 0] : Fin 2 → ℝ)) ∈ U :=
    ⟨hw.1, cons_zero ▸ mem_ball_self S.innerRadius_spec.1⟩
  have hopen : IsOpen (sectionIncl (M.cover.system hv hL) p
      (ContinuousLinearMap.id ℝ (M.data.Parameter × (Fin 2 → ℝ))) ⁻¹'
      gluedDomain (M.cover.reading hv hL) U fun _ => M.radius) :=
    (isOpen_gluedDomain hp hp' _ (M.isOpen_params.2.2.1.prod isOpen_ball) _).preimage
      (sectionIncl (M.cover.system hv hL) p _).continuous
  have hG := ((contDiffOn_sectionMap (hp' := hp') (hG := M.cover.isProduct_glue hv hL') hp
    (ℓ := ContinuousLinearMap.id ℝ (M.data.Parameter × (Fin 2 → ℝ)))
    (S.isSmoothStripCoeff_split Js)).contDiffAt (hopen.mem_nhds (x := ((w.1, ![0, 0]), w.2))
      ⟨hU, fun j => ⟨hU, (hw.2 j).2⟩⟩)).of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  exact hG.comp ((0 : ℝ), w) (((contDiff_fst.comp contDiff_snd).prodMk
    (contDiff_cons.comp contDiff_fst)).prodMk
    (contDiff_snd.comp contDiff_snd)).contDiffAt

/-- **Without offset it is the equation of the structure.** -/
theorem splitEquation_zero (Js : H.structuresSplitOver V)
    (w : M.data.Parameter × (M.cover.system hv hL).sections p) :
    S.splitEquation hv hL hL' hp' Js (0, w) =
      M.structureEquation hv hL hL' hp' (ContinuousLinearMap.id ℝ M.data.Parameter) Js w := by
  refine Subtype.ext (congrArg (combineValue (M.cover.gluing hv hL') p)
    (funext fun j => stripMap_congr (funext fun x => ?_)))
  have h : S.term 0 j x = 0 := by
    rw [Strips.East.LevelSplit.term]
    split_ifs <;> simp [correctionTerm_zero]
  simp only [TR.jetExpr, readAt_apply, sectionIncl_apply, ContinuousLinearMap.id_apply, cons_zero,
    h, map_zero, add_zero]

/-- **The zeros of the map.**  Near a small family of sections at which a structure on the fibres
is the leading coefficient it vanishes exactly where the equations with the offsets hold. -/
theorem eventually_splitEquation_eq_zero_iff
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
    (hp : 2 < p) (hp' : p ≠ ⊤) {r c : ℝ} (hr : M.IsChangeRadius r) (hc : c < r)
    {ξ : (M.cover.system hv (M.isFrame hbd hv)).sections p}
    (hξ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p ξ.1 i) x‖ ≤ c)
    {K : Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hK : M.cover.IsFibreStructure (M.cover.frameChange M.centre) K)
    (hKeq : ∀ i, ∀ q ∈ (M.cover.chart i).source, q ∈ tsupport (M.cover.psi i) → q ∉ E →
      M.lead i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))
        (M.base, M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q) = K i q)
    (Js : H.structuresSplitOver V) (hJs : J p₀ = Js.1) :
    ∀ᶠ a in 𝓝 ((0 : ℝ), ((0 : M.data.Parameter), ξ)),
      S.splitEquation hv (M.isFrame hbd hv)
          (SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK) hp' Js a = 0 ↔
        S.SolvesEquations hv hbd ![0, a.1] ((p₀, a.2.1), a.2.2.1) := by
  classical
  have hev := M.eventually_combineValue_eq_zero_iff hv hbd hp hp' hr hc ξ.1 hξ K hK hKeq
  have hL := M.isFrame hbd hv
  have hmap : Tendsto (fun z : ℝ × (M.data.Parameter × (M.cover.system hv hL).sections p) =>
      ((p₀, z.2.1), (z.2.2 : Fin M.cover.size → TR.StripSections 1 p)))
      (𝓝 ((0 : ℝ), ((0 : M.data.Parameter), ξ))) (𝓝 (M.base, ξ.1)) :=
    Continuous.tendsto' ((continuous_const.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))) _ _ rfl
  have hd : ∀ᶠ z in 𝓝 ((0 : ℝ), ((0 : M.data.Parameter), ξ)),
      (![0, z.1] : Fin 2 → ℝ) ∈ ball (0 : Fin 2 → ℝ) S.innerRadius :=
    ((contDiff_cons.continuous.comp continuous_fst).tendsto' _ (0 : Fin 2 → ℝ)
      (by exact cons_zero)).eventually (ball_mem_nhds _ S.innerRadius_spec.1)
  refine ((hmap.eventually hev).and hd).mono fun z h => ?_
  obtain ⟨d, β, η⟩ := z
  obtain ⟨hz, hzero⟩ := h.1
  have hzd := h.2
  have hrd : ∀ i, readAt (M.cover.reading hv hL) i
      (((β, ![0, d]) : M.data.Parameter × (Fin 2 → ℝ)), η.1) ∈
        TR.stripDomain (M.params ×ˢ ball (0 : Fin 2 → ℝ) S.innerRadius) M.radius := fun i => by
    have h2 := (hz.2 i).2
    simp only [readAt_apply] at h2 ⊢
    exact ⟨⟨hz.1.2, hzd⟩, h2⟩
  refine (Subtype.ext_iff.trans (iff_of_eq (congrArg (· = _)
    (S.coe_splitEquation hv hL _ hp' Js (d, (β, η)))))).trans (hzero
    (fun i => TR.stripMap (fun x z => M.pathLead Js.1 i x (z.1.1, z.2))
      (fun x z => M.pathZero Js.1 i x (z.1.1, z.2) + scalarEquiv.symm (S.term z.1.2 i x))
      (readAt (M.cover.reading hv hL) i
        (((β, ![0, d]) : M.data.Parameter × (Fin 2 → ℝ)), η.1)))
    (fun i x => TR.jetExpr (M.lead i) (S.zero ![0, d] i) x
    ((p₀, β), CR.jet (combine (M.cover.reading hv hL) p η.1 i) x)) (fun i => ?_)
    fun i j hij x hx hψi hψj => ?_)
  · refine ((S.isSmoothStripCoeff_split Js i).stripMap_ae hp hp' (hrd i)).trans
      (Eventually.of_forall fun x => ?_)
    simp only [zero, TR.jetExpr, readAt_apply, M.lead_eq_pathLead i, M.zero_eq_pathZero i, hJs]
  · simp only [zero, TR.jetExpr, S.term_eq_zero_of_overlap _ hij hx hψj, map_zero, add_zero]

end BorderedFloer.Isotopy.East.LevelSplit
