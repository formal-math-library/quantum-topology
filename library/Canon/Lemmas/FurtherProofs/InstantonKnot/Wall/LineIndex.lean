/-
The index of the deformation operator of a line bundle on the product of a surface and a plane.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmLocalisation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.KernelSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.LineSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.RealKernel

/-!
# The deformation operator of a line bundle

The deformation operator of the connection of a line bundle is the sum of the operators on real
forms and on forms with values in the line bundle.  On the product of a surface of positive
curvature and a flat plane the first one has the index zero.

## Main results

* `FurtherProofs.InstantonKnot.LineBundle.index_deformationOperator`: the index.
* `FurtherProofs.InstantonKnot.index_wallLine`: for the bundle of the wall it is four.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Values

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- The sums of real forms and of forms with values in the line bundle. -/
private def sumMap : (Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 μ × Lp (PiLp 2 fun _ : Fin 4 => ℂ) 2 μ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 μ :=
  (realForm.toContinuousLinearMap.compLpL 2 μ).coprod (lineForm.toContinuousLinearMap.compLpL 2 μ)

private theorem coeFn_sumMap (p) :
    sumMap μ p =ᵐ[μ] fun x => realForm (p.1 x) + lineForm (p.2 x) :=
  (Lp.coeFn_add (realForm.toContinuousLinearMap.compLpL 2 μ p.1)
    (lineForm.toContinuousLinearMap.compLpL 2 μ p.2)).trans
      ((ContinuousLinearMap.coeFn_compLpL _ _).add (ContinuousLinearMap.coeFn_compLpL _ _))

/-- Every square integrable form is such a sum. -/
private def sumValues :
    (Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 μ × Lp (PiLp 2 fun _ : Fin 4 => ℂ) 2 μ) ≃L[ℝ]
      Lp (ImaginaryForm 4) 2 μ :=
  .equivOfInverse (sumMap μ) ((realPart.compLpL 2 μ).prod (linePart.compLpL 2 μ))
    (fun p => by
      refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
      · filter_upwards [ContinuousLinearMap.coeFn_compLpL realPart (sumMap μ p), coeFn_sumMap μ p]
          with x h1 h2
        exact h1.trans ((congrArg realPart h2).trans (realPart_add _ _))
      · filter_upwards [ContinuousLinearMap.coeFn_compLpL linePart (sumMap μ p), coeFn_sumMap μ p]
          with x h1 h2
        exact h1.trans ((congrArg linePart h2).trans (linePart_add _ _)))
    (fun f => Lp.ext (by
      filter_upwards [coeFn_sumMap μ (realPart.compLpL 2 μ f, linePart.compLpL 2 μ f),
        ContinuousLinearMap.coeFn_compLpL realPart f,
        ContinuousLinearMap.coeFn_compLpL linePart f] with x h1 h2 h3
      refine h1.trans ?_
      rw [h2, h3]
      exact realForm_realPart_add _))

end Values

/-- **The index** is that of the operator on the forms with values in the line bundle. -/
theorem LineBundle.index_deformationOperator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] {T : MetricFrame I M 4} (L : LineBundle T) {κ : ℝ}
    (hT : T.IsSurfaceTimesPlane κ) (hκ : 0 < κ) (hb : ∃ K, ∀ x, ‖(0 : M → FormSpace) x‖ ≤ K) :
    (L.toQuaternionBundle.deformationOperator L.toQuaternionBundle.isConnection_zero
      hb).toLinearMap.index = L.toMetricBundle.formDeformation.toLinearMap.index := by
  obtain ⟨e, he⟩ := L.exists_sumJets
  obtain ⟨h1, h2⟩ := FloerAnalysis.isFredholm_prodMap
    ((MetricBundle.trivial T ℝ).isParallelSymbol_valueSymbol.isFredholm_of_compactSpace
      isDiracSymbol_valueSymbol 0).1
    (L.toMetricBundle.isParallelSymbol_valueSymbol.isFredholm_of_compactSpace
      isDiracSymbol_valueSymbol 0).1
  rw [(FloerAnalysis.isFredholm_index_eq_of_intertwine h1
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.trans e.toContinuousLinearEquiv)
    (sumValues T.volume) (u' := L.toQuaternionBundle.deformationOperator
      L.toQuaternionBundle.isConnection_zero hb) ?_).2, h2]
  · exact (congrArg (· + _) (hT.index_formDeformation hκ)).trans (zero_add _)
  · refine (congrArg IsCompactOperator (funext fun p => sub_eq_zero.2 ?_)).mpr
      (isCompactOperator_zero (M₂ := Lp (ImaginaryForm 4) 2 T.volume))
    exact (congrArg _ (he _)).trans (Lp.ext ((L.coeFn_deformationOperator_add p.1 p.2 hb).trans
      (coeFn_sumMap T.volume ((MetricBundle.trivial T ℝ).formDeformation p.1,
        L.toMetricBundle.formDeformation p.2)).symm))

/-- **The index for the bundle of the wall.** -/
theorem index_wallLine {r : ℝ} (hr : 0 ≤ r) (hb) :
    ((wallLine r).toQuaternionBundle.deformationOperator
      (wallLine r).toQuaternionBundle.isConnection_zero hb).toLinearMap.index = 4 := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : ConnectedSpace (FlatTorus 2) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  obtain ⟨e, -⟩ := exists_kernelEquiv r
  rw [(wallLine r).index_deformationOperator (isSurfaceTimesPlane_wallMetric r) four_pos,
    ← (hasConstantCurvature_wallLine r).finrank_ker (isSurfaceTimesPlane_wallMetric r) two_pos
      (by norm_num) (by nlinarith [Real.one_le_exp hr]), ← e.toLinearEquiv.finrank_eq]
  simp [Complex.finrank_real_complex]

end FurtherProofs.InstantonKnot
