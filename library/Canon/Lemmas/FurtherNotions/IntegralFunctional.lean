import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Mathlib.Topology.UrysohnsLemma

/-!
# The integral as an additive functional

The integral of continuous forms of top degree with compact support over an oriented manifold is the
only additive functional whose values on the forms supported in the domain of a chart are the
integrals of their coefficients.  So it does not depend on the partition of unity.

## Main results

* `Manifold.integral_eq_chartFrame`: forms supported in the domain of a chart.
* `Manifold.forall_eq_integral_iff`: the characterisation.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F}

/-- The integral of a form supported in the domain of a chart is that of its coefficient. -/
theorem integral_eq_chartFrame (o : Orientation I M) (hα : ContinuousInCharts I α)
    (hαc : IsCompact (closure {x | α x ≠ 0})) (h : k = finrank ℝ E) {c : M}
    (hc : closure {x | α x ≠ 0} ⊆ (extChartAt I c).source) :
    integral I o α = ∫ y in (extChartAt I c).target,
      frameSign (o.toFun ((extChartAt I c).symm y)) (chartFrame I c ((extChartAt I c).symm y)) •
        α ((extChartAt I c).symm y)
          (fun i => chartFrame I c ((extChartAt I c).symm y) (Fin.cast h i))
      ∂(finBasis ℝ E).addHaar := by
  classical
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let ρ := (chartPartition I M).1.toPartitionOfUnity
  let D := formDensity I o α h (finBasis ℝ E)
  have hD : HasCompactSupport D := hasCompactSupport_formDensity I o hαc h _
  have hDc : IsContinuousDensity I D := isContinuousDensity_formDensity I o hα h _
  have hDα : ∀ x, D x ≠ 0 → x ∈ closure {x | α x ≠ 0} := fun x hx =>
    subset_closure fun h0 => hx (formDensity_eq_zero I o α h _ h0)
  obtain ⟨f, hf, -, hfc, -⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hαc
    (isOpen_extChartAt_source (I := I) c) hc
  have hfin : {i | (support (ρ i) ∩ tsupport D).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hD
  have hS : ∀ i, (support (ρ i) ∩ tsupport D).Nonempty → i ∈ hfin.toFinset := fun i hi => by
    simpa using hi
  have h₁ : integral I o α = ∑ᶠ i, chartIntegral I (finBasis ℝ E).addHaar D i (ρ i) := by
    rw [integral, dif_pos h]
    exact chartSum_eq_finsum_chartIntegral I o α h _ _ (fun i => ⇑(ρ i)) id
  have h₂ : ∀ i, chartIntegral I (finBasis ℝ E).addHaar D i (ρ i) =
      chartIntegral I (finBasis ℝ E).addHaar D c fun x => f x * ρ i x := fun i => by
    rw [chartIntegral_congr_chart I _ D c i _ fun x hx => ⟨hfc (subset_tsupport _
      (left_ne_zero_of_mul hx)), chartPartition_isSubordinate I i (subset_tsupport _
        (right_ne_zero_of_mul hx))⟩]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases h0 : D ((extChartAt I i).symm y) = 0
    · exact ((congrArg _ h0).trans (smul_zero _)).trans ((congrArg _ h0).trans (smul_zero _)).symm
    · simp only [hf (hDα _ h0), Pi.one_apply, one_mul]
      rfl
  rw [h₁, finsum_congr h₂, finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun i hi => by
      by_contra hi'
      refine hi (chartIntegral_eq_zero I _ D c _ fun x => ?_)
      by_contra hne
      push Not at hne
      exact hi' (hS i ⟨x, right_ne_zero_of_mul hne.1, subset_tsupport D hne.2⟩),
    ← chartIntegral_eq_sum_mul I _ hD hDc ρ _ hS c f.continuous hfc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have h₃ := frameSign_smul_apply_chartFrame I o α h c ((extChartAt I c).symm y)
  refine Eq.trans ?_ h₃.symm
  by_cases h0 : D ((extChartAt I c).symm y) = 0
  · exact ((congrArg _ h0).trans (smul_zero _)).trans ((congrArg _ h0).trans (smul_zero _)).symm
  · simp only [hf (hDα _ h0), Pi.one_apply, one_mul]
    rfl

/-- **The integral is the only additive functional** on the continuous forms of top degree with
compact support whose value on a form supported in the domain of a chart is the integral of its
coefficient. -/
theorem forall_eq_integral_iff (o : Orientation I M) (h : k = finrank ℝ E)
    {J : ((x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F) → F} :
    (∀ α, ContinuousInCharts I α → IsCompact (closure {x | α x ≠ 0}) → J α = integral I o α) ↔
      (∀ α β, ContinuousInCharts I α → IsCompact (closure {x | α x ≠ 0}) →
        ContinuousInCharts I β → IsCompact (closure {x | β x ≠ 0}) → J (α + β) = J α + J β) ∧
      ∀ c α, ContinuousInCharts I α → IsCompact (closure {x | α x ≠ 0}) →
        closure {x | α x ≠ 0} ⊆ (extChartAt I c).source →
          J α = ∫ y in (extChartAt I c).target,
            frameSign (o.toFun ((extChartAt I c).symm y))
                (chartFrame I c ((extChartAt I c).symm y)) •
              α ((extChartAt I c).symm y)
                (fun i => chartFrame I c ((extChartAt I c).symm y) (Fin.cast h i))
            ∂(finBasis ℝ E).addHaar := by
  classical
  have hadd : ∀ α β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F, ContinuousInCharts I α →
      IsCompact (closure {x | α x ≠ 0}) → ContinuousInCharts I β →
        IsCompact (closure {x | β x ≠ 0}) → ContinuousInCharts I (α + β) ∧
          IsCompact (closure {x | (α + β) x ≠ 0}) := fun α β hα hαc hβ hβc =>
    ⟨hα.add I hβ, (hαc.union hβc).of_isClosed_subset isClosed_closure <| by
      rw [← closure_union]
      refine closure_mono fun x hx => or_iff_not_imp_left.2 fun h1 h2 => hx ?_
      exact (congrArg₂ (· + ·) (not_not.1 h1) h2).trans (add_zero _)⟩
  have hint : ∀ α β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F, ContinuousInCharts I α →
      IsCompact (closure {x | α x ≠ 0}) → ContinuousInCharts I β →
        IsCompact (closure {x | β x ≠ 0}) →
          integral I o (α + β) = integral I o α + integral I o β := fun α β hα hαc hβ hβc => by
    unfold integral
    rw [dif_pos h, dif_pos h, dif_pos h]
    exact chartSum_add I o hα hαc hβ hβc h (finBasis ℝ E)
      (chartPartition I M).1.toPartitionOfUnity id (chartPartition_isSubordinate I)
  refine ⟨fun H => ⟨fun α β hα hαc hβ hβc => ?_, fun c α hα hαc hc => ?_⟩, ?_⟩
  · rw [H _ (hadd α β hα hαc hβ hβc).1 (hadd α β hα hαc hβ hβc).2, H α hα hαc, H β hβ hβc,
      hint α β hα hαc hβ hβc]
  · rw [H α hα hαc, integral_eq_chartFrame o hα hαc h hc]
  · rintro ⟨H, H'⟩ α hα hαc
    let ρ := (chartPartition I M).1.toPartitionOfUnity
    have hρ : ∀ i, ContinuousInCharts I (fun x => ρ i x • α x) ∧
        IsCompact (closure {x | ρ i x • α x ≠ 0}) ∧
          closure {x | ρ i x • α x ≠ 0} ⊆ (extChartAt I i).source := fun i =>
      ⟨fun c v => (ρ i).continuous.continuousOn.smul (hα c v),
        hαc.of_isClosed_subset isClosed_closure (closure_mono fun x hx => right_ne_zero_of_smul hx),
        (closure_mono fun x hx => left_ne_zero_of_smul hx).trans (chartPartition_isSubordinate I i)⟩
    have hfin : {i | (support (ρ i) ∩ closure {x | α x ≠ 0}).Nonempty}.Finite :=
      ρ.locallyFinite.finite_nonempty_inter_compact hαc
    have hsum : α = ∑ i ∈ hfin.toFinset, fun x => ρ i x • α x := funext fun x => by
      rw [Finset.sum_apply, ← Finset.sum_smul]
      by_cases h0 : α x = 0
      · rw [h0, smul_zero]
      · rw [← finsum_eq_sum_of_support_subset _ fun i hi => hfin.mem_toFinset.2
          ⟨x, hi, subset_closure h0⟩, ρ.sum_eq_one (mem_univ x), one_smul]
    have key : ∀ T : Finset M, ContinuousInCharts I (∑ i ∈ T, fun x => ρ i x • α x) ∧
        IsCompact (closure {x | (∑ i ∈ T, fun x => ρ i x • α x) x ≠ 0}) ∧
          J (∑ i ∈ T, fun x => ρ i x • α x) = integral I o (∑ i ∈ T, fun x => ρ i x • α x) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        have h₁ : ContinuousInCharts I (0 : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F) :=
          fun _ _ => continuousOn_const
        have h₂ : IsCompact
            (closure {x | (0 : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F) x ≠ 0}) := by simp
        have h₃ := H 0 0 h₁ h₂ h₁ h₂
        have h₄ := hint 0 0 h₁ h₂ h₁ h₂
        rw [add_zero, left_eq_add] at h₃ h₄
        exact ⟨h₁, h₂, h₃.trans h₄.symm⟩
      | insert i T hi ih =>
        rw [Finset.sum_insert hi]
        obtain ⟨h₁, h₂⟩ := hadd _ _ (hρ i).1 (hρ i).2.1 ih.1 ih.2.1
        refine ⟨h₁, h₂, ?_⟩
        rw [H _ _ (hρ i).1 (hρ i).2.1 ih.1 ih.2.1, hint _ _ (hρ i).1 (hρ i).2.1 ih.1 ih.2.1,
          ih.2.2, H' i _ (hρ i).1 (hρ i).2.1 (hρ i).2.2,
          integral_eq_chartFrame o (hρ i).1 (hρ i).2.1 h (hρ i).2.2]
    rw [hsum]
    exact (key _).2.2

end Manifold
