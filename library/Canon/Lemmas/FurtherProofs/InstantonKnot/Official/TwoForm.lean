/-
Two-forms with values in the adjoint bundle in the charts.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Calculus

/-!
# Two-forms in the charts

The values of a two-form with values in the adjoint bundle on the vectors of the frame can be
computed in every chart.

## Main result

* `FurtherProofs.InstantonKnot.Official.chartTurn_toTwoForm`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FarTopology.Excision FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M] {A : BifoldAtlas n I M (∅ : Set M)}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {β : FrameTwoForm A} {i : A.Index} {p : M}

/-- **A two-form in a chart.** -/
theorem chartTurn_toTwoForm (hβ : P.IsTwoForm β) (hi : p ∈ A.chart i '' A.domain i) (a b : Fin n) :
    chartTurn (I := I) g ho hA P i p (toTwoForm (I := I) g ho hA β a b p) =
      ∑ μ, ∑ ν, (coordinates A i p ((frameCover (I := I) g ho hA).toMetricFrame.frame a p) μ *
        coordinates A i p ((frameCover (I := I) g ho hA).toMetricFrame.frame b p) ν) •
          spinValue (β i (inv A i p) μ ν) := by
  set k := baseChart (I := I) g ho hA p
  have hk : p ∈ A.chart k '' A.domain k := mem_baseChart g ho hA p
  obtain ⟨U, ψ, hl, hU, hψ, hψ'⟩ := isLift_wholeSection (I := I) hA hi hk
  set r := inv A k p
  have hβ' (μ ν : Fin n) := hβ.2.2.2.2 k i U ψ hl r hU (isFree_of_mem_domain (inv_spec hk).1) μ ν
  rw [hψ'] at hβ'
  have hc (a α : Fin n) : coordinates A i p
      ((frameCover (I := I) g ho hA).toMetricFrame.frame a p) α =
        ∑ μ, jacobian ψ r α μ * column g k a r μ := by
    have h1 := coordinates_apply (I := I) (hA k) (hA i) hk hi (chartFrame g k a p)
    rw [coordinates_chartFrame g (hA k) hk, ← hψ] at h1
    refine (congrArg (fun v : Coord n => v α) h1).trans ?_
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (column g k a r)]
    simp [map_sum, jacobian, mul_comm, r]
  have h1 : toTwoForm (I := I) g ho hA β a b p = spinValue (∑ μ, ∑ ν,
      (column g k a r μ * column g k b r ν) • β k r μ ν) := by
    simp only [← spinCLM_apply, map_sum, map_smul]
    rfl
  have h2 : ∑ μ, ∑ ν, (coordinates A i p
      ((frameCover (I := I) g ho hA).toMetricFrame.frame a p) μ *
        coordinates A i p ((frameCover (I := I) g ho hA).toMetricFrame.frame b p) ν) •
          spinValue (β i (inv A i p) μ ν) = spinValue (∑ μ, ∑ ν,
            (column g k a r μ * column g k b r ν) • ∑ α, ∑ γ,
              (jacobian ψ r α μ * jacobian ψ r γ ν) • β i (inv A i p) α γ) := by
    have h3 (μ ν : Fin n) : (column g k a r μ * column g k b r ν) • ∑ α, ∑ γ,
        (jacobian ψ r α μ * jacobian ψ r γ ν) • β i (inv A i p) α γ = ∑ α, ∑ γ,
          ((jacobian ψ r α μ * column g k a r μ) * (jacobian ψ r γ ν * column g k b r ν)) •
            β i (inv A i p) α γ := by
      simp only [Finset.smul_sum, smul_smul]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ =>
        congrArg (· • _) (by ring)
    have h4 (f : Fin n → Fin n → Fin n → Fin n → ℍ[ℝ]) :
        ∑ α, ∑ γ, ∑ μ, ∑ ν, f α γ μ ν = ∑ μ, ∑ ν, ∑ α, ∑ γ, f α γ μ ν := by
      refine (Finset.sum_congr rfl fun α _ => Finset.sum_comm).trans (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun μ _ => ?_))
      exact (Finset.sum_congr rfl fun α _ => Finset.sum_comm).trans Finset.sum_comm
    simp only [h3, ← spinCLM_apply, map_sum, map_smul, hc, Finset.sum_mul_sum, Finset.sum_smul]
    exact h4 _
  rw [h1, h2]
  refine quaternionTurn_spinValue_of_mul (isRotation_change P hA hi hk) ?_ ?_
  · simp only [star_sum_end3, star_smul_end3, hβ.2.2.1, smul_neg, Finset.sum_neg_distrib]
  · simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_end3, mul_smul_end3]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => congrArg _ ?_
    have h := hβ' μ ν
    simp only [Finset.sum_mul, smul_mul_end3] at h
    exact h

end FurtherProofs.InstantonKnot.Official
