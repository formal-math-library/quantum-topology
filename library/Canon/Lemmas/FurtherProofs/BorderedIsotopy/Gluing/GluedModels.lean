/-
Gluing two regular models of twisted curves.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.GluedNormalised
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.ModelPiece

/-!
# Gluing two regular models of twisted curves

The equations of the structures around the zeros of two stories that meet at a generator are levels
with one neck, whatever their twists.  So, normalised by linear maps that do not see the ends, they
glue for every long neck to one zero near the pregluing, the normalisations vanish on its
increments, and every small matched pair of increments has its weighted parts.  A static story is
normalised by a functional, a moving one by nothing.

## Main definitions

* `BorderedFloer.Isotopy.CurveModel.levelEquation`: the equation of a level around a family.
* `BorderedFloer.Isotopy.CurveModel.levelFunctional`: a linear map of families on increments.

## Main results

* `BorderedFloer.Isotopy.exists_glued_models`: **gluing two models**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover

noncomputable section

set_option maxSynthPendingDepth 3

namespace BorderedFloer.Isotopy

open Strips Strips.Gluing Strips.Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace CurveModel

variable {H : TwistedDiagram Z} {V : Set H.Surface}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Jp : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V Jp U₀ p₀ u v Pm Pp E ι κ) (hv : IsStripMap v Pm Pp)
  (hL : M.cover.IsFrame (M.cover.frameChange M.centre))
  {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
  (hL' : M.cover.IsFrame L')

/-- The equation of a structure around a family, on increments. -/
def levelEquation (hp' : p ≠ ⊤) (J : H.structuresSplitOver V)
    (ξ : (M.cover.system hv hL).sections p)
    (x : M.data.Parameter × (M.cover.system hv hL).sections p) :
    (M.cover.system hv hL').values p :=
  M.structureEquation hv hL hL' hp' (ContinuousLinearMap.id ℝ M.data.Parameter) J ((0, ξ) + x)

/-- A linear map of families as one of parameters and sections. -/
def levelFunctional {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : (Fin M.cover.size → TR.StripSections 1 p) →L[ℝ] F) :
    M.data.Parameter × (M.cover.system hv hL).sections p →L[ℝ] F :=
  l.comp (((M.cover.system hv hL).sections p).subtypeL.comp
    (ContinuousLinearMap.snd ℝ M.data.Parameter _))

/-- Its values. -/
theorem levelFunctional_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : (Fin M.cover.size → TR.StripSections 1 p) →L[ℝ] F)
    (x : M.data.Parameter × (M.cover.system hv hL).sections p) :
    M.levelFunctional hv hL l x = l x.2.1 := rfl

end CurveModel

variable {H₁ H₂ : TwistedDiagram Z} {V₁ : Set H₁.Surface} {V₂ : Set H₂.Surface}
  {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [ChartedSpace (EuclideanHalfSpace 2) X₁] [ChartedSpace (EuclideanHalfSpace 2) X₂]
  [BorderedRiemannSurface X₁] [BorderedRiemannSurface X₂] [CompactSpace X₁] [CompactSpace X₂]
  {P₁ P₂ : Type} [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [NormedAddCommGroup P₂]
  [NormedSpace ℝ P₂] {Jp₁ : P₁ → EndomorphismPath 𝓘(ℝ, ℂ) H₁.Surface}
  {Jp₂ : P₂ → EndomorphismPath 𝓘(ℝ, ℂ) H₂.Surface}
  {U₁ : Set P₁} {U₂ : Set P₂} {p₁ : P₁} {p₂ : P₂}
  {u₁ : X₁ → H₁.Surface} {v₁ : X₁ → ℂ} {Pm₁ Pp₁ E₁ : Set X₁} {u₂ : X₂ → H₂.Surface}
  {v₂ : X₂ → ℂ} {Pm₂ Pp₂ E₂ : Set X₂} {ι₁ κ₁ ι₂ κ₂ : Type} [Fintype ι₁] [Fintype κ₁]
  [Fintype ι₂] [Fintype κ₂] {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [CompleteSpace F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]

set_option maxHeartbeats 1600000 in
/-- **Gluing two models.**  Two regular zeros of models with one neck, with normalisations that do
not see the ends, glue for all long necks. -/
theorem exists_glued_models (hp : 2 < p) (hp' : p ≠ ⊤) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections 1 p) GLUA.isTimeInvariant_strip K)
    (J₁ : H₁.structuresSplitOver V₁) (J₂ : H₂.structuresSplitOver V₂) {γ : Type*} [Fintype γ]
    (M₁ : CurveModel H₁ V₁ Jp₁ U₁ p₁ u₁ v₁ Pm₁ Pp₁ E₁ ι₁ κ₁)
    (M₂ : CurveModel H₂ V₂ Jp₂ U₂ p₂ u₂ v₂ Pm₂ Pp₂ E₂ ι₂ κ₂)
    {hv₁ : IsStripMap v₁ Pm₁ Pp₁} {hv₂ : IsStripMap v₂ Pm₂ Pp₂}
    {hL₁ : M₁.cover.IsFrame (M₁.cover.frameChange M₁.centre)}
    {hL₂ : M₂.cover.IsFrame (M₂.cover.frameChange M₂.centre)}
    {L₁ : Fin M₁.cover.size → Fin M₁.cover.size → X₁ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    {L₂ : Fin M₂.cover.size → Fin M₂.cover.size → X₂ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    {hL₁' : M₁.cover.IsFrame L₁} {hL₂' : M₂.cover.IsFrame L₂}
    {ch : γ ↪ Fin M₁.cover.size} {ch' : γ ↪ Fin M₂.cover.size}
    {a₀ : γ → TR.LeadCoeff 1 NeckParam} {b₀ : γ → TR.ZeroCoeff 1 NeckParam} {ρ₀ : ℝ}
    (h₀ : ∀ m, TR.IsSmoothStripCoeff (univ : Set NeckParam) ρ₀ 0 (a₀ m) (b₀ m))
    (hstat : ∀ m, ∀ x ∈ strip, ∀ c, ∀ w ∈ ball (0 : Fin 1 → ℂ) ρ₀,
      a₀ m (GLUA.timeShift c x) (0, w) = a₀ m x (0, w) ∧
        b₀ m (GLUA.timeShift c x) (0, w) = b₀ m x (0, w))
    {r₀ : ℝ} (hS : IsIsolatedCharts (M₁.cover.system hv₁ hL₁).glue ch (Ici r₀))
    (hS' : IsIsolatedCharts (M₁.cover.system hv₁ hL₁').glue ch (Ici r₀))
    (hr : IsIsolatedCharts (M₁.cover.reading hv₁ hL₁) ch (Ici r₀))
    (hG : IsIsolatedCharts (M₁.cover.gluing hv₁ hL₁') ch (Ici r₀))
    (hend : ∀ m, ∀ x ∈ strip, x.2 ∈ Ici r₀ → ∀ q ∈ M₁.params,
      ∀ w ∈ ball (0 : Fin 1 → ℂ) ρ₀,
        M₁.pathLead J₁.1 (ch m) x (q, w) = a₀ m x (0, w) ∧
          M₁.pathZero J₁.1 (ch m) x (q, w) = b₀ m x (0, w))
    (hT : IsIsolatedCharts (M₂.cover.system hv₂ hL₂).glue ch' (Iic (-r₀)))
    (hT' : IsIsolatedCharts (M₂.cover.system hv₂ hL₂').glue ch' (Iic (-r₀)))
    (hr' : IsIsolatedCharts (M₂.cover.reading hv₂ hL₂) ch' (Iic (-r₀)))
    (hG' : IsIsolatedCharts (M₂.cover.gluing hv₂ hL₂') ch' (Iic (-r₀)))
    (hend' : ∀ m, ∀ x ∈ strip, x.2 ∈ Iic (-r₀) → ∀ q ∈ M₂.params,
      ∀ w ∈ ball (0 : Fin 1 → ℂ) ρ₀,
        M₂.pathLead J₂.1 (ch' m) x (q, w) = a₀ m x (0, w) ∧
          M₂.pathZero J₂.1 (ch' m) x (q, w) = b₀ m x (0, w))
    {ξ₁ : (M₁.cover.system hv₁ hL₁).sections p} {ξ₂ : (M₂.cover.system hv₂ hL₂).sections p}
    (hz₁ : ((0 : M₁.data.Parameter), ξ₁.1) ∈
      gluedDomain (M₁.cover.reading hv₁ hL₁) M₁.params fun _ => M₁.radius)
    (hz₂ : ((0 : M₂.data.Parameter), ξ₂.1) ∈
      gluedDomain (M₂.cover.reading hv₂ hL₂) M₂.params fun _ => M₂.radius)
    (hc₁ : (fun m => ξ₁.1 (ch m)) ∈ neckDomain (univ : Set NeckParam) fun _ : γ => ρ₀)
    (hc₂ : (fun m => ξ₂.1 (ch' m)) ∈ neckDomain (univ : Set NeckParam) fun _ : γ => ρ₀)
    (h0₁ : M₁.levelEquation hv₁ hL₁ hL₁' hp' J₁ ξ₁ 0 = 0)
    (h0₂ : M₂.levelEquation hv₂ hL₂ hL₂' hp' J₂ ξ₂ 0 = 0)
    {l₁ : (Fin M₁.cover.size → TR.StripSections 1 p) →L[ℝ] F₁}
    {l₂ : (Fin M₂.cover.size → TR.StripSections 1 p) →L[ℝ] F₂}
    (e₁ : (M₁.data.Parameter × (M₁.cover.system hv₁ hL₁).sections p) ≃L[ℝ]
      (M₁.cover.system hv₁ hL₁').values p × F₁)
    (he₁ : ∀ x, e₁ x = (M₁.structureDeriv hv₁ hL₁ hL₁' hp'
      (ContinuousLinearMap.id ℝ M₁.data.Parameter) J₁ (0, ξ₁) x, l₁ x.2.1))
    (e₂ : (M₂.data.Parameter × (M₂.cover.system hv₂ hL₂).sections p) ≃L[ℝ]
      (M₂.cover.system hv₂ hL₂').values p × F₂)
    (he₂ : ∀ x, e₂ x = (M₂.structureDeriv hv₂ hL₂ hL₂' hp'
      (ContinuousLinearMap.id ℝ M₂.data.Parameter) J₂ (0, ξ₂) x, l₂ x.2.1))
    {R : ℝ} (hR : R < r₀)
    (hl₁ : ∀ η : Fin M₁.cover.size → TR.StripSections 1 p, (∀ j, η j = 0 ∨
      (j ∈ range ch ∧ ∀ z ∈ strip, |z.2| ≤ R → CR.rep (η j) z = 0)) → l₁ η = 0)
    (hl₂ : ∀ η : Fin M₂.cover.size → TR.StripSections 1 p, (∀ j, η j = 0 ∨
      (j ∈ range ch' ∧ ∀ z ∈ strip, |z.2| ≤ R → CR.rep (η j) z = 0)) → l₂ η = 0) :
    let N₁ := M₁.levelEquation hv₁ hL₁ hL₁' hp' J₁ ξ₁
    let N₂ := M₂.levelEquation hv₂ hL₂ hL₂' hp' J₂ ξ₂
    let L₁ := M₁.levelFunctional hv₁ hL₁ l₁
    let L₂ := M₂.levelFunctional hv₂ hL₂ l₂
    let E₁ := (sectionEnd hp' hp hW hS.1).withParam M₁.data.Parameter
    let E₂ := (sectionEnd hp' hp hW hT.1).withParam M₂.data.Parameter
    let f₀ := valueEnd (p := p) hp' hS'.1
    let f₀' := valueEnd (p := p) hp' hT'.1
    ∃ m > 0, ∀ δ > 0, ∃ s₀ : ℝ, ∀ s > s₀, ∀ (hs : 2 * r₀ ≤ s), 0 < s →
      let c₁ := piIsometry γ (hW.shiftEquiv s) fun m => ξ₁.1 (ch m)
      let c₂ := piIsometry γ (hW.shiftEquiv (-s)) fun m => ξ₂.1 (ch' m)
      let e₁' := (isNeck_neckMul hW).leftEnd E₁ hs
      let e₂' := (isNeck_neckMul hW).rightEnd E₂ hs
      let f₁ := isNeck_neckValueMul.leftEnd f₀ hs
      let f₂ := isNeck_neckValueMul.rightEnd f₀' hs
      let P := pregluing (neckLeft s) (neckRight s) e₁' e₂' c₁ c₂
      ∃ η ∈ gluedSpace (neckWeight s) (neckLeft s) (neckRight s) e₁' e₂',
        ‖P + η‖ ≤ δ ∧ IsGluedZero (neckWeight s) f₁ f₂ N₁ N₂ L₁ L₂ P η ∧
        L₁ (P.1 + η.1) = 0 ∧ L₂ (P.2 + η.2) = 0 ∧
        ∀ y : (M₁.data.Parameter × (M₁.cover.system hv₁ hL₁).sections p) ×
            (M₂.data.Parameter × (M₂.cover.system hv₂ hL₂).sections p),
          IsSmallIncrement ch (M₁.cover.reading hv₁ hL₁) m y.1 →
          IsSmallIncrement ch' (M₂.cover.reading hv₂ hL₂) m y.2 →
          IsMatchedPair (neckWeight s) e₁' e₂' f₁ f₂ N₁ N₂ L₁ L₂ c₁ c₂ y →
          e₁'.mul (neckWeight s) y.1 = e₁'.mul (neckWeight s) (P.1 + η.1) ∧
            e₂'.mul (1 - neckWeight s) y.2 =
              e₂'.mul (1 - neckWeight s) (P.2 + η.2) := by
  intro N₁ N₂ L₁ L₂ E₁ E₂ f₀ f₀'
  have : CompleteSpace ((M₁.cover.system hv₁ hL₁).sections p) :=
    (M₁.cover.system hv₁ hL₁).completeSpace_sections hp hp'
  have : CompleteSpace ((M₂.cover.system hv₂ hL₂).sections p) :=
    (M₂.cover.system hv₂ hL₂).completeSpace_sections hp hp'
  have hK₁ := contDiffOn_coefficients_structure J₁
  have hK₂ := contDiffOn_coefficients_structure J₂
  have hin₁ : ∀ f ∈ supportedIn (Ici r₀), ∀ w, L₁ (E₁.inn (neckMul γ hW f w)) = 0 :=
    fun f hf w => eq_zero_of_inn (Q := M₁.data.Parameter) (F := F₁) (R := R) hp hp' hW hS
      (fun t ht h => absurd (((le_abs_self t).trans ht).trans_lt hR) (not_lt.2 h)) hl₁ hf w
  have hin₂ : ∀ f ∈ supportedIn (Iic (-r₀)), ∀ w, L₂ (E₂.inn (neckMul γ hW f w)) = 0 :=
    fun f hf w => eq_zero_of_inn (Q := M₂.data.Parameter) (F := F₂) (R := R) hp hp' hW hT
      (fun t ht h => by
        have h' : t ≤ -r₀ := h
        linarith [neg_abs_le t]) hl₂ hf w
  exact exists_glued_normalised (z := ((0 : M₁.data.Parameter), ξ₁.1))
    (z' := ((0 : M₂.data.Parameter), ξ₂.1)) (N := N₁) (N' := N₂)
    (D := M₁.structureDeriv hv₁ hL₁ hL₁' hp' (ContinuousLinearMap.id ℝ M₁.data.Parameter) J₁
      (0, ξ₁))
    (D' := M₂.structureDeriv hv₂ hL₂ hL₂' hp' (ContinuousLinearMap.id ℝ M₂.data.Parameter) J₂
      (0, ξ₂))
    (l := L₁) (l' := L₂)
    hp hp' hW isOpen_univ (mem_univ _) h₀ hstat M₁.isOpen_params.2.2.1
    (fun j => M₁.isSmoothStripCoeff_path hK₁ j) hS hS' hr hG hend hz₁ hc₁ (fun _ => rfl)
    (fun x => M₁.coe_structureDeriv (ℓ := ContinuousLinearMap.id ℝ M₁.data.Parameter) hp J₁ hz₁ x)
    h0₁ e₁ he₁ hin₁ M₂.isOpen_params.2.2.1
    (fun j => M₂.isSmoothStripCoeff_path hK₂ j) hT hT' hr' hG' hend' hz₂ hc₂ (fun _ => rfl)
    (fun x => M₂.coe_structureDeriv (ℓ := ContinuousLinearMap.id ℝ M₂.data.Parameter) hp J₂ hz₂ x)
    h0₂ e₂ he₂ hin₂

end BorderedFloer.Isotopy
