/-
Operators over a cylinder on a sum of two bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SumOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SumTerms

/-!
# Sums of bundles and operators over a cylinder

An operator over a cylinder on a sum of two bundles is a direct sum if its slice terms act on both
parts.  Conversely, the direct sum of two operators whose terms have limits is such an operator.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.lineOperator_prod`: direct sums.
* `FurtherProofs.InstantonKnot.MetricBundle.prodMap_mem_lineOperators`: direct sums have limits.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace WithLp

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- An operator which is carried to an operator of a class. -/
private theorem carry_back {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {a : E ≃L[ℝ] G} {b : F ≃L[ℝ] H} {D : E →L[ℝ] F}
    {T : G →L[ℝ] H}
    (h : b.toContinuousLinearMap ∘L D ∘L a.symm.toContinuousLinearMap = T) :
    b.symm.toContinuousLinearMap ∘L T ∘L a.toContinuousLinearMap = D := by
  rw [← h]
  ext x
  simp

namespace MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V V' X X' W W' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup X'] [InnerProductSpace ℝ X']
  [FiniteDimensional ℝ X'] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W'] {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame V'}
  {G : MetricBundle Ψ.frame.cylinder X} {G' : MetricBundle Ψ.frame.cylinder X'}
  {γ : Fin (n + 1) → X →L[ℝ] W} {γ' : Fin (n + 1) → X' →L[ℝ] W'} {L : X →L[ℝ] V} {L' : X' →L[ℝ] V'}
  {K : V →L[ℝ] W} {K' : V' →L[ℝ] W'} {L₀ : WithLp 2 (X × X') →L[ℝ] WithLp 2 (V × V')}
  {K₀ : WithLp 2 (V × V') →L[ℝ] WithLp 2 (W × W')}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] [FiniteDimensional ℝ X]
  [FiniteDimensional ℝ X'] in
/-- Maps which act on both parts of the fibres. -/
theorem lpProd_compLpL {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (h : ∀ p, L₀ p = toLp 2 (L p.fst, L' p.snd)) (f : Lp (WithLp 2 (X × X')) 2 μ) :
    lpProd V V' μ (L₀.compLpL 2 μ f) =
      (L.compLpL 2 μ).prodMap (L'.compLpL 2 μ) (lpProd X X' μ f) := by
  refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
  · filter_upwards [(fstL 2 ℝ V V').coeFn_compLpL (p := 2) (L₀.compLpL 2 μ f),
      L₀.coeFn_compLpL (p := 2) f, L.coeFn_compLpL (p := 2) (lpProd X X' μ f).1,
      (fstL 2 ℝ X X').coeFn_compLpL (p := 2) f] with x h1 h2 h3 h4
    refine h1.trans (Eq.trans ?_ (h3.trans (congrArg L h4)).symm)
    rw [h2, h]
    rfl
  · filter_upwards [(sndL 2 ℝ V V').coeFn_compLpL (p := 2) (L₀.compLpL 2 μ f),
      L₀.coeFn_compLpL (p := 2) f, L'.coeFn_compLpL (p := 2) (lpProd X X' μ f).2,
      (sndL 2 ℝ X X').coeFn_compLpL (p := 2) f] with x h1 h2 h3 h4
    refine h1.trans (Eq.trans ?_ (h3.trans (congrArg L' h4)).symm)
    rw [h2, h]
    rfl

variable {b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {b' : ℝ →ᵇ Completion (SmoothSection F') →L[ℝ] Completion (SmoothSection F')}
  {c : ℝ →ᵇ Completion (SmoothSection (F.prod F')) →L[ℝ] Completion (SmoothSection (F.prod F'))}

/-- **Operators over a cylinder on a sum** are direct sums if their terms act on both parts. -/
theorem lineOperator_prod (h : ∀ p, L₀ p = toLp 2 (L p.fst, L' p.snd))
    (h' : ∀ p, K₀ p = toLp 2 (K p.fst, K' p.snd)) (hc : ∀ t, c t = prodTerm F F' (b t, b' t)) :
    (lpProd W W' Ψ.frame.cylinder.volume).toContinuousLinearMap ∘L
      (F.prod F').lineOperator (G.prod G') (prodSymbol γ γ') L₀ K₀ c ∘L
        (prodJets G G').symm.toContinuousLinearMap =
          (F.lineOperator G γ L K b).prodMap (F'.lineOperator G' γ' L' K' b') :=
  diracOperator_prod fun f => by
    refine (lpProd_compLpL h' _).trans ?_
    have h1 := (lpProd_sliceTerm hc (L₀.compLpL 2 Ψ.frame.cylinder.volume f)).trans
      (congrArg ((F.sliceTerm b).prodMap (F'.sliceTerm b')) (lpProd_compLpL h f))
    exact Prod.ext (congrArg (K.compLpL 2 Ψ.frame.cylinder.volume) (congrArg Prod.fst h1))
      (congrArg (K'.compLpL 2 Ψ.frame.cylinder.volume) (congrArg Prod.snd h1))

/-- **Direct sums of operators over a cylinder with limits** have limits. -/
theorem prodMap_mem_lineOperators (h : ∀ p, L₀ p = toLp 2 (L p.fst, L' p.snd))
    (h' : ∀ p, K₀ p = toLp 2 (K p.fst, K' p.snd))
    {β₀ β₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {β₀' β₁' : Completion (SmoothSection F') →L[ℝ] Completion (SmoothSection F')}
    {T₁ : G.jets →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume}
    {T₂ : G'.jets →L[ℝ] Lp W' 2 Ψ.frame.cylinder.volume}
    (h₁ : T₁ ∈ F.lineOperators G γ L K β₀ β₁) (h₂ : T₂ ∈ F'.lineOperators G' γ' L' K' β₀' β₁') :
    T₁.prodMap T₂ ∈ carriedClass (prodJets G G') (lpProd W W' Ψ.frame.cylinder.volume)
      ((F.prod F').lineOperators (G.prod G') (prodSymbol γ γ') L₀ K₀ (prodTerm F F' (β₀, β₀'))
        (prodTerm F F' (β₁, β₁'))) := by
  obtain ⟨b, hb, hb', e₁⟩ := h₁
  obtain ⟨b', hb₀, hb₀', e₂⟩ := h₂
  refine (exists_prodTerm b b').elim fun c hc => ⟨c, ?_, ?_, ?_⟩
  · simp only [hc]
    exact ((prodTerm F F').continuous.tendsto _).comp (hb.prodMk_nhds hb₀)
  · simp only [hc]
    exact ((prodTerm F F').continuous.tendsto _).comp (hb'.prodMk_nhds hb₀')
  · exact carry_back ((lineOperator_prod h h' hc).trans (congrArg₂ _ e₁ e₂).symm)

end MetricBundle

end FurtherProofs.InstantonKnot
