/-
The values of the linearised monopole equations which fix the gauge.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Laplacian
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.OwnMetric
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.NearTransforms

/-!
# Values which fix the gauge

At an irreducible solution of a family of Seiberg-Witten equations on a four-manifold with ends the
linearised problem takes all values which consist of a function only, if its range is closed: in the
directions of the gauge group it is the operator `d*d + |φ|²`.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.mem_range_of_hasPhaseGap`.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory WithLp Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- The pair whose form has a function as its first component. -/
private theorem exists_ofFunction {K : Set M} (hK : IsCompact K) {G : T.Stretch}
    (hG : ∀ x ∉ K, G.toFun x = 1) :
    ∃ ι : Lp ℝ 2 (T.stretch G).volume →L[ℝ] Lp PairSpace 2 T.volume,
      (∀ (f : Lp ℝ 2 (T.stretch G).volume) (h : M → ℝ), f =ᵐ[(T.stretch G).volume] h →
        ι f =ᵐ[T.volume] fun x => toLp 2 (toLp 2 (Fin.cons (h x) 0), 0)) ∧
      ∀ g : Lp PairSpace 2 T.volume,
        (∀ᵐ x ∂T.volume, (∀ i : Fin 3, (g x).fst i.succ = 0) ∧ (g x).snd = 0) → ∃ f, ι f = g := by
  obtain ⟨hμ, ι, hι, hι'⟩ := exists_lpEquiv ℝ hK hG
  set A : ℝ →L[ℝ] PairSpace := .toSpanSingleton ℝ (toLp 2 (toLp 2 (Fin.cons 1 0), 0))
  have hA (r : ℝ) : A r = toLp 2 (toLp 2 (Fin.cons r 0), 0) := by
    refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) (smul_zero r))
    refine Fin.cases ?_ (fun i => ?_) i
    · exact mul_one r
    · exact mul_zero r
  refine ⟨A.compLpL 2 T.volume ∘L ι.symm.toContinuousLinearMap, fun f h hf => ?_, fun g hg => ?_⟩
  · filter_upwards [A.coeFn_compLpL (ι.symm f), hι' f, (hμ _).1 hf] with x h1 h2 h3
    exact h1.trans ((hA _).trans (by rw [h2, h3]))
  · set B : PairSpace →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 ∘L fstL 2 ℝ _ _
    refine ⟨ι (B.compLpL 2 T.volume g), Lp.ext ?_⟩
    have h0 : ι.symm (ι (B.compLpL 2 T.volume g)) = B.compLpL 2 T.volume g := ι.symm_apply_apply _
    filter_upwards [A.coeFn_compLpL (ι.symm (ι (B.compLpL 2 T.volume g))), B.coeFn_compLpL g, hg]
      with x h1 h2 h3
    refine h1.trans ((hA _).trans ?_)
    rw [h0, h2]
    refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) h3.2.symm)
    exact Fin.cases rfl (fun i => (h3.1 i).symm) i

variable [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {κ : Type*} [Finite κ] {e : κ → T.End J} {τ : M → ℝ} {P : S.Family Λ}
  {c : Λ → (M → PairSpace) → Φ}

/-- **Values which fix the gauge.**  At an irreducible solution the linearised problem takes all
values which consist of a function only, if its range is closed. -/
theorem Family.mem_range_of_hasPhaseGap (he : IsEndSystem τ e) (hc : S.theory.IsCondition c)
    {z : Λ × (M → PairSpace)} (hz : (P.problem c).IsSolution z) {C : ℝ≥0}
    (hC : HasPhaseGap T (fun x => (z.2 x).snd) C)
    {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hL : (P.problem c).IsLinearization z L)
    (hr : IsClosed ((L ∘L .inr ℝ Λ S.pairs.jets).range : Set (Lp PairSpace 2 T.volume × Φ)))
    {g : Lp PairSpace 2 T.volume}
    (hg : ∀ᵐ x ∂T.volume, (∀ i : Fin 3, (g x).fst i.succ = 0) ∧ (g x).snd = 0) :
    (g, 0) ∈ (L ∘L .inr ℝ Λ S.pairs.jets).range := by
  obtain ⟨l, u⟩ := z
  obtain ⟨N, hN, hN'⟩ := he.exists_isCurvatureBound_forms
  obtain ⟨D, hD⟩ := S.exists_isMetricBound hN hN' P.isSmoothFamily_metric P.isCompact_core
    (fun l x hx => P.metric_eq_one l hx) l
  have hD := hD.self_of_nhds
  obtain ⟨ι, hι, hι'⟩ := exists_ofFunction P.isCompact_core fun x hx => P.metric_eq_one l hx
  obtain ⟨f, rfl⟩ := hι' g hg
  have h1 : Continuous fun f => (ι f, (0 : Φ)) := ι.continuous.prodMk continuous_const
  refine (hC.of_isJetField hD.isJetField hD.isJetField_symm).mem_of_isClosed
    (he.isSecondExhaustion.stretch P.isCompact_core fun x hx => P.metric_eq_one l hx)
      hD.isCurvatureBound (hr.preimage h1) (fun ξ hξ hξc f hf => ?_) f
  obtain ⟨K, hK⟩ := (isSmooth_gaugeDirection hξ hz.isField.1).exists_isJet
    (hasCompactSupport_gaugeDirection hξc)
  exact ⟨K, Prod.ext (Lp.ext ((Family.coeFn_linearization_gaugeDirection hz.isField.1
    hz.equation_eq_zero hL hξ hK).trans (hι f _ hf).symm))
      (snd_linearization_gaugeDirection hc hz.isField hL hξ hξc hK)⟩

end FurtherProofs.MonopoleKnot.SpincBundle
