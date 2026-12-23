/-
The index of the linearised Seiberg-Witten equations does not depend on the metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.LowerTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Change

/-!
# The linearised equations for all metrics

Two Riemannian metrics which agree off a compact set are joined by a straight line.  Along it the
linearised Seiberg-Witten equations stay a Fredholm operator, so their index is the same for both
metrics.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.IsEquationDeriv.isFredholm_index_eq`: the index does not
  depend on the metric.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {u : M → PairSpace} {G : T.Stretch} {K : Set M}
  {D : S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume}

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- There is one operator of the linearised equations. -/
theorem IsEquationDeriv.eq {D' : S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume}
    (h : S.IsEquationDeriv G u D) (h' : S.IsEquationDeriv G u D') : D = D' := by
  refine ContinuousLinearMap.ext fun J => ?_
  refine MetricBundle.jets_induction (P := fun J => D J = D' J)
    (isClosed_eq D.continuous D'.continuous) (fun J w _ hJ => Lp.ext ?_) J
  filter_upwards [h J w hJ, h' J w hJ] with x h1 h2 using h1.trans h2.symm

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The symbol for the first metric. -/
private theorem fieldMulL_symbol_one (h : MemLp (fun _ : M => symbolMap pairSymbol ∘L
      MetricBundle.gradientMap 1 (matrixMap 1)) ∞ T.volume) :
    fieldMulL T.volume _ h = (symbolMap pairSymbol).compLpL 2 T.volume := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [coeFn_fieldMulL h f, (symbolMap pairSymbol).coeFn_compLpL f] with x h1 h2
  have h3 : MetricBundle.gradientMap 1 (matrixMap 1) (f x) = f x := by
    refine PiLp.ext fun i => ?_
    rw [MetricBundle.gradientMap_apply, matrixMap_one]
    simp [Matrix.one_apply]
  exact h1.trans ((congrArg _ h3).trans h2.symm)

/-- Compact terms do not change the index. -/
private theorem isFredholm_index_eq_of_eq_add {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {v v₀ a a₀ c d b : X →L[ℝ] Y} (hv : v = a + c + d) (hv₀ : v₀ = a₀ + c)
    (hd : IsCompactOperator d) (h : (a₀ + (c + b)).IsFredholm → (a + (c + b)).IsFredholm ∧
      (a + (c + b)).toLinearMap.index = (a₀ + (c + b)).toLinearMap.index)
    (h₀ : (v₀ + b).IsFredholm) :
    (v + b).IsFredholm ∧ (v + b).toLinearMap.index = (v₀ + b).toLinearMap.index := by
  have h1 : v + b = a + (c + b) + d := by
    rw [hv]
    abel
  rw [hv₀, add_assoc] at h₀ ⊢
  have h2 := FloerAnalysis.isFredholm_add_compact (h h₀).1 hd
  rw [h1]
  exact ⟨h2.1, h2.2.trans (h h₀).2⟩

/-- **The index does not depend on the metric.** -/
theorem IsEquationDeriv.isFredholm_index_eq (hu : S.theory.IsField u) (hK : IsCompact K)
    (hG : ∀ y ∉ K, G.toFun y = 1) (hG' : ∀ y, (G.toFun y).PosDef) (hD : S.IsEquationDeriv G u D)
    (hm : MemLp (fun y => (pairProduct (u y)).toContinuousLinearMap) ∞ T.volume)
    {b : S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume} (hb : S.pairs.IsLowerTerm b)
    (h1 : (S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm) + b).IsFredholm) :
    (D + b).IsFredholm ∧ (D + b).toLinearMap.index =
      (S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm) + b).toLinearMap.index := by
  obtain ⟨β, hβ, hβ0, h2⟩ := exists_isEquationDeriv_eq hu hK hG
  have h3 := MetricBundle.isFredholm_index_eq_of_posDef continuous_matrixMap
    (fun G hG => S.isChange_stretch hK hG) (fun G => (S.stretch G).isParallelSymbol_pairSymbol)
    isDiracSymbol_pairSymbol hK hG' hG (S.memLp_symbol hK hG) (S.memLp_symbol (G := 1) hK
      fun _ _ => rfl) ((MetricBundle.isLowerTerm_fieldMulL hm).add hb)
  rw [fieldMulL_symbol_one] at h3
  exact isFredholm_index_eq_of_eq_add (hD.eq h2) rfl
    (S.pairs.isCompactOperator_fieldMulL hβ hK hβ0) h3 h1

end FurtherProofs.MonopoleKnot.SpincBundle
