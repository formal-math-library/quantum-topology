/-
Complex structures which commute with the symbol of the deformation operator for another metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.StructureMatrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.MovingMetric

/-!
# The symbol for another metric is complex linear

Matrices act on the components of imaginary one-forms on an Euclidean space of dimension four.  If a
matrix is a complex structure which commutes with the symbol of the deformation operator, then the
symbol for another metric is complex linear for the complex structure in the frame of this metric.

## Main results

* `FurtherProofs.InstantonKnot.changeForm_mul`: products of matrices act one after another.
* `FurtherProofs.InstantonKnot.changeForm_productMatrix`: the product with a self-dual two-form.
* `FurtherProofs.InstantonKnot.metricSymbol_mapForm`: **the symbol is complex linear.**
-/

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Products of matrices act one after another. -/
theorem changeForm_mul (m m' : Matrix (Fin 4) (Fin 4) ℝ) (a : ImaginaryForm 4) :
    changeForm (m * m') a = changeForm m (changeForm m' a) :=
  toForm.injective (PiLp.ext fun i => by
    simp only [toForm_changeForm]
    exact (sum_smul_sum_smul m m' (toForm a) i).symm)

theorem changeForm_neg (m : Matrix (Fin 4) (Fin 4) ℝ) (a : ImaginaryForm 4) :
    changeForm (-m) a = -changeForm m a :=
  toForm.injective (PiLp.ext fun i => by
    rw [map_neg, PiLp.neg_apply, toForm_changeForm, toForm_changeForm]
    simp)

/-- The symbol of the deformation operator. -/
theorem changeForm_symbolMatrix (k : Fin 4) : changeForm (symbolMatrix k) = imaginarySymbol k :=
  ContinuousLinearMap.ext fun a => toForm.injective (PiLp.ext fun i => by
    rw [toForm_changeForm, toForm_imaginarySymbol, valueSymbol_apply])

/-- **The product with a self-dual two-form.** -/
theorem changeForm_productMatrix (w : PiLp 2 fun _ : Fin 4 => ℝ) (a : ImaginaryForm 4) :
    changeForm (productMatrix w) a = imaginaryProduct w a :=
  toForm.injective (PiLp.ext fun i => by
    rw [toForm_changeForm, toForm_imaginaryProduct, formProduct_apply])

/-- **The symbol for another metric** commutes with complex structures. -/
theorem metricSymbol_mapForm {m Z S : Matrix (Fin 4) (Fin 4) ℝ} (h : m * Z = S * m)
    (hS : ∀ k, symbolMatrix k * S = S * symbolMatrix k)
    (b : PiLp 2 fun _ : Fin 4 => ImaginaryForm 4) :
    metricSymbol m (mapForm 4 (changeForm Z).toLinearMap b) = changeForm S (metricSymbol m b) := by
  have h1 (b : PiLp 2 fun _ : Fin 4 => ImaginaryForm 4) :
      metricSymbol m b = ∑ k, ∑ j, m k j • changeForm (symbolMatrix k * m) (b j) := by
    refine (symbolMap_apply imaginarySymbol _).trans (Finset.sum_congr rfl fun k _ => ?_)
    refine (congrArg (imaginarySymbol k)
      (MetricBundle.gradientMap_apply m (changeForm m) b k)).trans ?_
    rw [map_sum]
    simp only [map_smul, changeForm_mul, changeForm_symbolMatrix]
  simp only [h1, map_sum, map_smul, mapForm_apply]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => congrArg _ ?_
  rw [← changeForm_mul, ← Matrix.mul_assoc S, ← hS, Matrix.mul_assoc _ S, ← h, ← Matrix.mul_assoc]
  exact (changeForm_mul _ Z (b j)).symm

end FurtherProofs.InstantonKnot
