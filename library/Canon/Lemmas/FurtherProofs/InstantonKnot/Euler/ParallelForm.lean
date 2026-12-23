/-
The index of real one-forms for metrics with a parallel self-dual two-form.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PairingTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Weight
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.EvenIndex

/-!
# Parallel self-dual two-forms

The product with a parallel self-dual two-form of length one is a complex structure on the one-forms
and on the pairs of a function and a self-dual two-form.  The operator `(d*, d⁺)` is complex linear,
with any exponential weight, so its index is even.

## Main result

* `FurtherProofs.InstantonKnot.even_index_of_parallelForm`: the index is even.
-/

open scoped Manifold ContDiff ENNReal
open Manifold MeasureTheory
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

/-- The index of a complex linear operator is even. -/
private theorem even_index_of_comm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {J : X →L[ℝ] X}
    {J' : Y →L[ℝ] Y} {D : X →L[ℝ] Y} (hJ : ∀ u, J (J u) = -u) (hJ' : ∀ f, J' (J' f) = -f)
    (h : ∀ u, D (J u) = J' (D u)) (hD : IsFredholm D) : Even D.toLinearMap.index := by
  have h1 : PropertyP.IsAlmostComplex J J' D := by
    rw [PropertyP.IsAlmostComplex, sub_eq_zero.2 (ContinuousLinearMap.ext h)]
    exact zero_mem _
  exact h1.even_index (ContinuousLinearMap.ext hJ) (ContinuousLinearMap.ext hJ') hD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {φ : M → ℝ} {w : M → PiLp 2 fun _ : Fin 4 => ℝ}

/-- **The index is even** if there is a parallel self-dual two-form of length one. -/
theorem even_index_of_parallelForm (hw : (trivial T ℝ).values.IsSmooth w)
    (hd : ∀ x, (trivial T ℝ).values.gradient w x = 0) (h0 : ∀ x, w x 0 = 0) (h1 : ∀ x, ‖w x‖ = 1)
    (hφ : T.IsExponent φ) (hL : IsFredholm ((trivial T ℝ).forms.diracOperator (valueSymbol ℝ)
      (T.weightTerm (valueSymbol ℝ) hφ))) :
    Even ((trivial T ℝ).forms.diracOperator (valueSymbol ℝ)
      (T.weightTerm (valueSymbol ℝ) hφ)).toLinearMap.index := by
  have hb : (trivial T ℝ).values.IsBounded w :=
    ⟨hw, 1, fun x => ⟨(h1 x).le, by rw [hd, norm_zero]; exact zero_le_one⟩⟩
  have hB := (trivial T ℝ).isParallelPairing_formProduct
  have h2 (x : M) (a : PiLp 2 fun _ : Fin 4 => ℝ) :
      formProduct ℝ (w x) (formProduct ℝ (w x) a) = -a := by
    rw [formProduct_formProduct (h0 x), h1, one_pow, one_smul]
  set S := fieldMulL T.volume _ (hb.memLp (formProduct ℝ)) with hS
  have hSf (f) : S f =ᵐ[T.volume] fun x => formProduct ℝ (w x) (f x) :=
    coeFn_fieldMulL (hb.memLp (formProduct ℝ)) f
  have h3 (f) : S (S f) = -f := by
    refine Lp.ext ?_
    filter_upwards [hSf f, hSf (S f), Lp.coeFn_neg f] with x h4 h5 h6
    rw [h5, h4, h6, h2, Pi.neg_apply]
  have hW (f) : T.weightTerm (valueSymbol ℝ) hφ (S f) = S (T.weightTerm (valueSymbol ℝ) hφ f) := by
    refine Lp.ext ?_
    filter_upwards [hSf f, hSf (T.weightTerm (valueSymbol ℝ) hφ f),
      T.coeFn_weightTerm (valueSymbol ℝ) hφ f, T.coeFn_weightTerm (valueSymbol ℝ) hφ (S f)]
      with x h4 h5 h6 h7
    rw [h7, h5, h6, h4, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, valueSymbol_formProduct]
  have h4 (u) : (trivial T ℝ).forms.diracOperator (valueSymbol ℝ) (T.weightTerm (valueSymbol ℝ) hφ)
      (pairJets hB hb u) = S ((trivial T ℝ).forms.diracOperator (valueSymbol ℝ)
        (T.weightTerm (valueSymbol ℝ) hφ) u) := by
    have h5 : fieldMulL T.volume _ (hb.memLp_gradient (symbolPairing (valueSymbol ℝ)
        (formProduct ℝ))) ((trivial T ℝ).forms.jetValue u) = 0 := by
      refine Lp.ext ?_
      filter_upwards [coeFn_fieldMulL (hb.memLp_gradient (symbolPairing (valueSymbol ℝ)
        (formProduct ℝ))) ((trivial T ℝ).forms.jetValue u),
        Lp.coeFn_zero (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume] with x h5 h6
      rw [h5, h6, hd, map_zero]
      rfl
    have h6 := diracOperator_pairJets (B' := formProduct ℝ) (γ := valueSymbol ℝ) hB
      (fun i p v => valueSymbol_formProduct p i v) hb u
    have h7 : (trivial T ℝ).forms.jetValue (pairJets hB hb u) =
      S ((trivial T ℝ).forms.jetValue u) := rfl
    rw [h5, add_zero] at h6
    refine (diracOperator_eq_add _).trans ((congrArg₂ (· + ·) h6 ((congrArg _ h7).trans
      (hW _))).trans ((map_add S _ _).symm.trans (congrArg S (diracOperator_eq_add u).symm)))
  have h5 (u) : pairJets hB hb (pairJets hB hb u) = -u :=
    (trivial T ℝ).forms.injective_jetValue
      ((h3 _).trans (map_neg (trivial T ℝ).forms.jetValue u).symm)
  exact even_index_of_comm h5 h3 h4 hL

end FurtherProofs.InstantonKnot
