/-
Signs of operators on pairs are signs of operators on paths of triples.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedMoving
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ComplexLabels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CornerSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceTurns

/-!
# Signs on pairs and on paths

Pairs over a cylinder are paths of triples over the slice.  So signs of the linearised monopole
equations over the cylinder in normal form are coherent signs of the evolution operators on paths,
and complex signs are carried to complex signs.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.areSigns_carried`: **coherent signs** on the paths.
* `FurtherProofs.MonopoleKnot.SliceDatum.isMultiple_carried_complexSigns`: complex signs.
-/

open scoped Manifold ContDiff BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open PropertyP (IsAlmostComplex)

/-- Complex linear isomorphisms carry complex signs to complex signs. -/
private theorem isMultiple_carried {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {J : E →L[ℝ] E} {J' : F →L[ℝ] F} {K : G →L[ℝ] G} {K' : H →L[ℝ] H} {a : E ≃L[ℝ] G}
    {b : F ≃L[ℝ] H} (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F)
    (ha : ∀ u, a (J u) = K (a u)) (hb : ∀ v, b (J' v) = K' (b v)) {𝒟 : Set (E →L[ℝ] F)}
    (h𝒟 : ∀ T ∈ 𝒟, IsAlmostComplex J J' T) {σ : BorderFunction E F}
    (hσ : IsMultiple 1 𝒟 σ (complexSigns J J')) :
    IsMultiple 1 (carriedClass a b 𝒟) (complexSigns K K') (σ.carried a b) := by
  intro p q S hS i
  have h1 := hσ _ (corner_carried_symm_mem hS) (isInvertible_carried i)
  have h2 := isMultiple_complexSigns hJ hJ' ha hb h𝒟 _ (corner_carried_symm_mem hS)
    (isInvertible_carried i)
  refine (one_mul _).symm.trans (h1.symm.trans ((one_mul _).symm.trans (h2.symm.trans ?_)))
  exact (congrArg (fun S => complexSigns K K' S)
    (carried_symm_carried (a := a.symm) (b := b.symm) S)).trans (one_mul _).symm

namespace SliceDatum

variable {D : SliceDatum}

/-- Operators on pairs are carried to operators on paths. -/
private theorem pairLp_lineOperator (c : ℝ →ᵇ D.ZeroTerm) (K : D.spinc.pairs.jets) :
    D.pairLp (MetricBundle.lineOperator (Ψ := D.metric.earlyEnd) D.pairs D.spinc.pairs pairSymbol
      slicePair.toContinuousLinearEquiv slicePair.symm.toContinuousLinearEquiv c K) =
    MetricBundle.lineOperator (Ψ := D.metric.earlyEnd) D.pairs D.pairs.cylinder
      (cylinderSymbol slicePairSymbol) (.id ℝ SlicePair) (.id ℝ SlicePair) c (D.pairJets K) :=
  (evolution_pairJets c K).symm.trans (DFunLike.congr_fun (MetricBundle.evolution_eq_lineOperator
    (Ψ := D.metric.earlyEnd) (F := D.pairs) slicePairSymbol c) _)

variable {𝓛 : Type*} {β : 𝓛 → D.ZeroTerm} [MulAction D.turns 𝓛] {C : Set 𝓛}
  {σ τ : 𝓛 → 𝓛 → BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}

private theorem carriedClass_lines (β₀ β₁ : D.ZeroTerm) :
    carriedClass D.pairJets D.pairLp (D.lines (-1) (by norm_num) β₀ β₁) =
      MetricBundle.lineOperators (Ψ := D.metric.earlyEnd) D.pairs D.pairs.cylinder
        (cylinderSymbol slicePairSymbol) (.id ℝ SlicePair) (.id ℝ SlicePair) β₀ β₁ :=
  carriedClass_lineOperators (Ψ := D.metric.earlyEnd) (F := D.pairs) (F' := D.spinc.pairs)
    (fun c K => pairLp_lineOperator c K)

private theorem orients_carried {β₀ β₁ : D.ZeroTerm} (h₀ : (D.line (.const ℝ β₀)).IsInvertible)
    (h₁ : (D.line (.const ℝ β₁)).IsInvertible)
    {σ : BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (h : Orients (D.lines (-1) (by norm_num) β₀ β₁) σ) :
    Orients (MetricBundle.lineOperators (Ψ := D.metric.earlyEnd) D.pairs D.pairs.cylinder
      (cylinderSymbol slicePairSymbol) (.id ℝ SlicePair) (.id ℝ SlicePair) β₀ β₁)
        (σ.carried D.pairJets D.pairLp) := by
  have h2 := h.carried (a := D.pairJets) (b := D.pairLp)
    (MetricBundle.isOperatorClass_lineOperators (Ψ := D.metric.earlyEnd)
      D.isIdentification_pairs h₀ h₁)
  exact (congrArg (Orients · (σ.carried D.pairJets D.pairLp)) (carriedClass_lines β₀ β₁)).mp h2

private theorem coeFn_jetValue_pairJets (K : D.spinc.pairs.jets) :
    D.pairs.cylinder.jetValue (D.pairJets K) =ᵐ[D.metric.cylinder.volume]
      fun p => slicePair (D.spinc.pairs.jetValue K p) := by
  rw [jetValue_pairJets]
  exact coeFn_pairLp _

private theorem multiplies_carried {β₀ β₁ β₂ : D.ZeroTerm} {a : ℝ}
    {σ₀ σ₁ σ₂ : BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (h : Multiplies atTop (D.cuts (-1) (by norm_num) a) 1 (D.lines (-1) (by norm_num) β₀ β₂) σ₀
      (D.lines (-1) (by norm_num) β₀ β₁) σ₁ (D.lines (-1) (by norm_num) β₁ β₂) σ₂) :
    Multiplies atTop (MetricFrame.End.laterPieces (Ψ := D.metric.earlyEnd) SlicePair
        D.pairs.isIdentification_translate a) 1
      (MetricBundle.lineOperators (Ψ := D.metric.earlyEnd) D.pairs D.pairs.cylinder
        (cylinderSymbol slicePairSymbol) (.id ℝ SlicePair) (.id ℝ SlicePair) β₀ β₂)
      (σ₀.carried D.pairJets D.pairLp)
      (MetricBundle.lineOperators (Ψ := D.metric.earlyEnd) D.pairs D.pairs.cylinder
        (cylinderSymbol slicePairSymbol) (.id ℝ SlicePair) (.id ℝ SlicePair) β₀ β₁)
      (σ₁.carried D.pairJets D.pairLp)
      (MetricBundle.lineOperators (Ψ := D.metric.earlyEnd) D.pairs D.pairs.cylinder
        (cylinderSymbol slicePairSymbol) (.id ℝ SlicePair) (.id ℝ SlicePair) β₁ β₂)
      (σ₂.carried D.pairJets D.pairLp) :=
  multiplies_carried_lineOperators (Ψ := D.metric.earlyEnd) (F := D.pairs)
    (F' := D.spinc.pairs) (fun c K => pairLp_lineOperator c K) D.isIdentification_pairs
    (A := slicePair.toContinuousLinearEquiv.toContinuousLinearMap)
    (B := slicePair.toContinuousLinearEquiv.toContinuousLinearMap)
    coeFn_jetValue_pairJets coeFn_pairLp h

/-- **Signs of the operators on pairs** in normal form are coherent signs of the operators on
paths. -/
theorem areSigns_carried (hβ : ∀ s, (D.line (.const ℝ (β s))).IsInvertible)
    (h : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
      (fun s t => D.lines (-1) (by norm_num) (β s) (β t)) D.jetTurns D.lpTurns C τ σ) :
    D.AreSigns β fun s t => (σ s t).carried D.pairJets D.pairLp where
  isInvertible s := by
    exact (congrArg ContinuousLinearMap.IsInvertible (MetricBundle.evolution_eq_lineOperator
      (Ψ := D.metric.earlyEnd) (F := D.pairs) slicePairSymbol _)).mp
        ((isInvertible_line_iff _).1 (hβ s))
  orients s t := orients_carried (hβ s) (hβ t) (h.orients s t)
  multiplies r s t := (h.multiplies r s t).mono fun a ha => multiplies_carried ha

/-- Operators whose limits are complex linear are almost complex linear. -/
private theorem isAlmostComplex_of_mem_lines {ε : ℝ} (hε : ε * ε = 1) {β₀ β₁ : D.ZeroTerm}
    (h₀ : D.IsComplexTerm β₀) (h₁ : D.IsComplexTerm β₁)
    {K : D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    (hK : K ∈ D.lines ε hε β₀ β₁) : IsAlmostComplex D.jetsI D.lpI K :=
  MetricBundle.isAlmostComplex_of_mem_lineOperators (Ψ := D.metric.cylinderEnd ε hε)
    (F := D.pairs) (F' := D.spinc.pairs) (γ := pairSymbol)
    (L := slicePair.toContinuousLinearEquiv) (L' := slicePair.symm.toContinuousLinearEquiv)
    D.isIdentification_pairs (A := D.jetsI) (A' := D.lpI) (Y := fun _ => pairI)
    (Y' := fun _ => pairI) coeFn_jetValue_jetsI coeFn_lpI jetsI_comp_jetsI lpI_comp_lpI
    (line_comp_jetsI h₀) (line_comp_jetsI h₁) hK

/-- **Complex signs** on pairs are complex signs on paths. -/
theorem isMultiple_carried_complexSigns {β₀ β₁ : D.ZeroTerm} (h₀ : D.IsComplexTerm β₀)
    (h₁ : D.IsComplexTerm β₁)
    {σ : BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hσ : IsMultiple 1 (D.lines (-1) (by norm_num) β₀ β₁) σ (complexSigns D.jetsI D.lpI)) :
    IsMultiple 1 (D.cylinderOperators β₀ β₁)
      (complexSigns D.isComplexField.jetsI D.isComplexField.lpI)
        (σ.carried D.pairJets D.pairLp) := by
  have h1 := isMultiple_carried jetsI_comp_jetsI lpI_comp_lpI pairJets_jetsI
    (fun v => (lpI_pairLp v).symm) (fun T hT => isAlmostComplex_of_mem_lines _ h₀ h₁ hT) hσ
  exact (congrArg (IsMultiple 1 · _ _) (carriedClass_lines β₀ β₁)).mp h1

end SliceDatum

end FurtherProofs.MonopoleKnot
