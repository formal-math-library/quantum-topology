/-
The defining integral of a propagator kernel for a form supported in one chart.
-/
import Canon.Gauge.AdjointForm
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.PointIntegral

/-!
# The integral of a kernel against a form supported in one chart

An integral over the configurations of one point of a form vanishing off a closed set in the
domain of one chart, where the sign of the chart is constant, is that sign times the Lebesgue
integral of the coefficient.  The pairing
of a kernel with a form is natural in linear changes of the vectors and additive in the form, so
in charts it is the pairing of the two readings.

## Main results

* `Gauge.AxelrodSinger.integral_eq_mul_of_supported`: the localisation.
* `Gauge.AxelrodSinger.kernelPairing_compContinuousLinearMap`,
  `Gauge.AxelrodSinger.kernelPairing_sum`.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Jacobi Jacobi.ConfigurationPartition
open scoped Manifold ContDiff

noncomputable section

namespace Gauge.AxelrodSinger

open Jacobi.Diagram (IsIntegralOverConfigurations configurationChartFrame)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

section Integral

variable [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (Fin 1 → M) → (Fin 1 × Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ} {r : ℝ} {c : M} {K : Set M}

/-- The coefficient of a form of top degree on one point in the chart at `c`. -/
def chartCoefficient
    (F : (Fin 1 → M) → (Fin 1 × Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ) (c : M)
    (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  F (fun _ => (extChartAt (𝓡 3) c).symm z)
    (configurationChartFrame (fun _ => c) fun _ => (extChartAt (𝓡 3) c).symm z)

/-- **An integral of a form supported in one chart where the orientation has a constant sign**
is the sign times the integral of the coefficient in that chart. -/
theorem integral_eq_mul_of_supported (h : IsIntegralOverConfigurations o F r) (hK : IsClosed K)
    (hKc : K ⊆ (extChartAt (𝓡 3) c).source) (hF : ∀ y u, y 0 ∉ K → F y u = 0) {σ : ℝ}
    (hσ : ∀ x ∈ K, coordinateSign o c x = σ) :
    r = σ * ∫ z in (extChartAt (𝓡 3) c).target, chartCoefficient F c z := by
  rw [← (integral_chart_of_isIntegralOverConfigurations h hK
    (by rwa [extChartAt_source] at hKc) hF).2, ← integral_const_mul]
  congr 1
  funext z
  rw [pointReading, configurationSign_eq, Fin.prod_univ_one]
  show coordinateSign o c ((extChartAt (𝓡 3) c).symm z) * chartCoefficient F c z = _
  by_cases hx : (extChartAt (𝓡 3) c).symm z ∈ K
  · rw [hσ _ hx]
  · have h0 : chartCoefficient F c z = 0 :=
      hF (fun _ => (extChartAt (𝓡 3) c).symm z) _ hx
    rw [h0, mul_zero, mul_zero]

end Integral

section Pairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [Group G] {P : PrincipalBundle G M}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)} {k : ℕ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The pairing is natural in linear changes of the vectors at the two points. -/
theorem kernelPairing_compContinuousLinearMap
    (ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E) (p q : P.E)
    (ξ : E) (A C : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (v : Fin k → EuclideanSpace ℝ (Fin 3)) (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    kernelPairing L ψ p q ξ (A ∘ v) (C ∘ w) =
      kernelPairing (fun _ _ => (L p q).compContinuousLinearMap (A.prodMap C))
        (fun _ => (ψ q).compContinuousLinearMap C) p q ξ v w := by
  simp only [kernelPairing, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  have hu : ∀ i : Fin (3 + k), Fin.append (fun j => ((0 : EuclideanSpace ℝ (Fin 3)), C (w j)))
      (fun j => (A (v j), (0 : EuclideanSpace ℝ (Fin 3)))) i =
      A.prodMap C (Fin.append (fun j => (0, w j)) (fun j => (v j, 0)) i) := by
    intro i
    induction i using Fin.addCases <;> simp
  simp only [Function.comp_apply, hu]
  congr 2
  · congr 2
    funext i
    fin_cases i <;> rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The pairing is additive in the form. -/
theorem kernelPairing_sum {ι : Type*} (S : Finset ι)
    (ψ : ι → P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E)
    (χ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E) (p q : P.E)
    (hχ : χ q = ∑ j ∈ S, ψ j q) (ξ : E) (v : Fin k → EuclideanSpace ℝ (Fin 3))
    (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    kernelPairing L χ p q ξ v w = ∑ j ∈ S, kernelPairing L (ψ j) p q ξ v w := by
  simp only [kernelPairing, hχ, ContinuousAlternatingMap.sum_apply, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The pairing with a form vanishing at the second point is zero. -/
theorem kernelPairing_of_eq_zero {ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
    {q : P.E} (hψ : ψ q = 0) (p : P.E) (ξ : E) (v : Fin k → EuclideanSpace ℝ (Fin 3))
    (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) : kernelPairing L ψ p q ξ v w = 0 := by
  simp [kernelPairing, hψ]

end Pairing

end Gauge.AxelrodSinger

end
