/-
The energy of monopoles of a given dimension on four-manifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.PhaseGap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Functional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Limits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Family

/-!
# The energy and the dimension

The limits of monopoles at the ends of a four-manifold are given up to gauge transformations, and
these change the functional by spectral flows.  So the dimension of monopoles with given classes of
limits determines the sum of the functionals, and it bounds the energy.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_isAsymptotic_isRepresentedBy`: the limits of
  a solution.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRegularSlices.exists_energy_le`: the bound of
  the energy.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε} {Λ Ψ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ]
  {P : S.Family Λ} {C : Λ → (M → PairSpace) → Ψ}

/-- **The limits of a solution** are, after a gauge transformation, monopoles over the given classes
of critical points. -/
theorem Ends.exists_isAsymptotic_isRepresentedBy [Finite κ] (hP : P.HasRegularSlices W C)
    {z : Λ × (M → PairSpace)} (hz : (P.problem C).IsSolution z) {x : ∀ k, (N k).CriticalClass}
    (hx : z.2 ∈ withLimits W.toEnd x) :
    ∃ w, S.theory.IsField w ∧ IsGaugeEquivalent T z.2 w ∧
      ∃ y : ∀ k, MonopoleFloer.Field (N k).Slice,
        (∀ k, (x k).IsRepresentedBy (y k)) ∧
          IsAsymptotic W.toEnd w y :=
  W.exists_isAsymptotic_of_mem_withLimits hP.isRegular hP.hasEnds hz hx

variable [SigmaCompactSpace M] [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Ψ]

/-- **The dimension bounds the energy** of solutions with given classes of limits and with
parameters in a compact set. -/
theorem Family.HasRegularSlices.exists_energy_le [Finite κ] (hP : P.HasRegularSlices W C)
    {K : Set Λ} (hK : IsCompact K) (x : ∀ k, (N k).CriticalClass) (d : ℤ) : ∃ R₀, ∀ R ≥ R₀, ∃ B : ℝ,
      ∀ z ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x d), z.1 ∈ K →
        ∫ y in {y | W.time y ≤ R}, (S.energyDensity (fun y => (z.2 y).fst) y + ‖(z.2 y).snd‖ ^ 4)
          ∂T.volume ≤ B ∧ ∀ k (s : ℝ), ∫ t in R..s, fieldInner (N k).frame
            ((W.toEnd k).gradient z.2 (ε k * t)) ((W.toEnd k).gradient z.2 (ε k * t)) ≤ B := by
  have := Fintype.ofFinite κ
  obtain ⟨R₀, hR₀⟩ := Family.exists_energy_le_of_isAsymptotic (τ := W.time) W.isEndSystem
    hP.hasEnds.isAdapted hP.isCondition hK
  refine ⟨R₀, fun R hR => ?_⟩
  obtain ⟨A, c, hA⟩ := hR₀ R hR
  by_cases h0 : ∃ z₀, z₀ ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x d)
  swap
  · exact ⟨0, fun z hz => absurd ⟨z, hz⟩ h0⟩
  obtain ⟨z₀, hz₀, hz₀x, hz₀d⟩ := h0
  obtain ⟨w₀, hw₀, hzw₀, y₀, hy₀, hwy₀⟩ := Ends.exists_isAsymptotic_isRepresentedBy hP hz₀ hz₀x
  have hn {y : ∀ k, MonopoleFloer.Field (N k).Slice}
      (hy : ∀ k, (x k).IsRepresentedBy (y k)) (k : κ) :
      (N k).IsNondegenerate (y k) := (hP.isRegular k).isNondegenerate (hy k).isMonopole
  have hg := P.isGaugeInvariant_problem hP.isCondition
  refine ⟨A * (c - ∑ k, ε k * (N k).functional (y₀ k)), fun z ⟨hz, hzx, hzd⟩ hzK => ?_⟩
  obtain ⟨w, hw, hzw, y, hy, hwy⟩ := Ends.exists_isAsymptotic_isRepresentedBy hP hz hzx
  -- the sum of the functionals is determined by the dimension
  have h1 : ∑ k, (W.toEnd k).flow (y₀ k) (y k) = 0 := by
    have h2 := hg.hasDimension hz₀.isField hw₀ hzw₀ hz₀d
    have h3 := hg.hasDimension hz.isField hw hzw hzd
    have h4 := Family.hasDimension_add_flow (τ := W.time) (Φ := W.toEnd) W.isEndSystem
      (l := z₀.1) (l' := z.1) (C := C) (C' := C) (d := d - finrank ℝ Λ + finrank ℝ Ψ)
      hP.hasEnds.isAdapted (hP.posDef _) hP.hasEnds.isAdapted (hP.posDef _) hP.isCondition
      (hn hy₀) (hn hy) hwy₀ hwy (by convert h2 using 1; ring)
    obtain ⟨L, hL, -, h3⟩ := h3
    obtain ⟨L', hL', -, h4⟩ := h4
    obtain rfl := hL.eq hL'
    linarith
  have h2 : ∑ k, ε k * (N k).functional (y k) = ∑ k, ε k * (N k).functional (y₀ k) := by
    have h3 (k : κ) := (W.toEnd k).flow_eq (hy₀ k) (hy k)
    have h4 : ∑ k, 2 * Real.pi ^ 2 * ((W.toEnd k).flow (y₀ k) (y k) : ℝ) = 0 := by
      rw [← Finset.mul_sum, ← Int.cast_sum, h1, Int.cast_zero, mul_zero]
    simp only [h3, mul_sub, Finset.sum_sub_distrib] at h4
    exact sub_eq_zero.1 h4
  rw [← h2]
  exact hA z hzK hz w hzw hw y hwy fun k => (hn hy k).1.smooth

end FurtherProofs.MonopoleKnot.SpincBundle
