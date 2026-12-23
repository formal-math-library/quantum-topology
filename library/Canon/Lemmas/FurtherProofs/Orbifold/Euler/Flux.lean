/-
The flux of a one-form without divergence through the slices of cylindrical ends, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Euler.WeightedDivergence
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Integral
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.TorusEnds

/-!
# The flux through slices over orbifolds

## Main results

* `FurtherProofs.Orbifold.IsEndSystem.sum_flux_eq_integral_divergence`: the sum over the ends
  and the divergence.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.Orbifold.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M (n + 1)} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

namespace IsEndSystem

variable {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J} (h : IsEndSystem τ Φ)
  {a : M → PiLp 2 fun _ : Fin (n + 1) => ℝ} (ha : (trivial T ℝ).forms.IsSmooth a)
include h ha

variable [MeasurableSpace E'] [BorelSpace E']

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [Fintype κ]

open PropertyP in
/-- **The fluxes of a form through the ends.**  If the divergence vanishes far out, their sum is its
integral. -/
theorem sum_flux_eq_integral_divergence [T2Space M] [I.Boundaryless] [J.Boundaryless] {R : ℝ}
    (h0 : ∀ x, R < τ x → (trivial T ℝ).divergence a x = 0) {c : κ → ℝ}
    (hc : ∀ k t, max 0 R < (Φ k).sign * t →
      ∫ y, a ((Φ k).map (t, y)) 0 ∂(Φ k).frame.volume = c k) :
    ∑ k, (Φ k).sign * c k = ∫ x, (trivial T ℝ).divergence a x ∂T.volume := by
  set r := max 0 R + 1
  have hr : 0 < r := by positivity
  set φ : M → ℝ := fun x => stepCutoff r (τ x)
  have hφ : IsSmoothFunction I φ := (contDiff_stepCutoff r).contMDiff.comp h.contMDiff
  have hφ' : (trivial T ℝ).IsSmooth φ := isSmooth_trivial.2 hφ
  have hφc : HasCompactSupport φ := HasCompactSupport.intro (h.isCompact_le (r + 1)) fun x hx =>
    stepCutoff_eq_zero (le_of_lt (not_le.1 hx))
  have i1 : Integrable (fun x => ⟪(trivial T ℝ).gradient φ x, a x⟫) T.volume :=
    ((isSmooth_gradient hφ').contMDiff_inner ha).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hφc fun x hx => by
        rw [gradient_eq_zero_of_notMem_tsupport hx, inner_zero_left])
  have h1 := (trivial T ℝ).integral_inner_divergence hφ' ha (.inl hφc)
  have h1' (x : M) :
      ⟪φ x, (trivial T ℝ).divergence a x⟫ = (trivial T ℝ).divergence a x := by
    rcases le_or_gt (τ x) R with hx | hx
    · rw [show φ x = 1 from stepCutoff_eq_one (by linarith [le_max_right 0 R])]
      exact mul_one _
    · rw [h0 x hx, inner_zero_right]
  simp only [h1'] at h1
  have h2 (x : M) (hx : τ x ≤ 0) : ⟪(trivial T ℝ).gradient φ x, a x⟫ = 0 := by
    have h3 : (trivial T ℝ).gradient φ x = 0 := by
      ext i
      rw [gradient_apply, deriv_trivial, T.frameDeriv_comp_real i
        ((contDiff_stepCutoff r).differentiable (by simp) _)
        (h.contMDiff.isDiffFunctionAt x),
        deriv_stepCutoff_eq_zero fun h => by linarith [h.1], zero_mul]
      rfl
    rw [h3, inner_zero_left]
  rw [h.integral_eq_sum i1 h2, ← Finset.sum_neg_distrib] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  have i2 : Integrable ((Φ k).pull fun x => ⟪(trivial T ℝ).gradient φ x, a x⟫)
      ((MeasureTheory.volume : Measure ℝ).prod (Φ k).frame.volume) := by
    rw [← MetricFrame.volume_cylinder, ← memLp_one_iff_integrable]
    exact (Φ k).isIdentification.memLp_indicator_comp (memLp_one_iff_integrable.2 i1)
  have h3 (t : ℝ) : ∫ y, (Φ k).pull (fun x => ⟪(trivial T ℝ).gradient φ x, a x⟫) (t, y)
      ∂(Φ k).frame.volume = (Ioi 0).indicator (_root_.deriv (stepCutoff r)) ((Φ k).sign * t) *
        ((Φ k).sign * c k) := by
    by_cases ht : 0 < (Φ k).sign * t
    · have hp (y : (Φ k).Slice) : (t, y) ∈ (Φ k).map.source := ((Φ k).mem_source_map _).2 ht
      have h4 (y : (Φ k).Slice) : (trivial T ℝ).gradient φ ((Φ k).map (t, y)) =
          EuclideanSpace.single 0 (_root_.deriv (stepCutoff r) ((Φ k).sign * t) * (Φ k).sign) := by
        refine (Φ k).gradient_map (f := fun t => stepCutoff r ((Φ k).sign * t))
          (fun p hp => congrArg (stepCutoff r) (h.apply_map k p hp)) (hp y)
          (hφ.isDiffFunctionAt _) ?_
        exact (((contDiff_stepCutoff r).differentiable (by simp) _).hasDerivAt.comp t
          ((hasDerivAt_id t).const_mul (Φ k).sign)).congr_deriv (by simp)
      simp only [MetricFrame.End.pull_apply _ (hp _), h4, EuclideanSpace.inner_single_left,
        conj_trivial, integral_const_mul, indicator_of_mem (mem_Ioi.2 ht), mul_assoc]
      rcases le_or_gt ((Φ k).sign * t) (max 0 R) with hR | hR
      · rw [deriv_stepCutoff_eq_zero fun h => by linarith [h.1], zero_mul, zero_mul]
      · rw [hc k t hR]
    · have hp (y : (Φ k).Slice) : (t, y) ∉ (Φ k).map.source :=
        fun h => ht (((Φ k).mem_source_map _).1 h)
      simp [MetricFrame.End.pull, hp, ht]
  rw [integral_prod _ i2]
  simp only [h3]
  rw [integral_mul_const, Measure.integral_comp_mul_left, integral_indicator measurableSet_Ioi,
    setIntegral_deriv_stepCutoff hr.le, abs_inv, (Φ k).abs_sign]
  simp

end IsEndSystem

end FurtherProofs.Orbifold
