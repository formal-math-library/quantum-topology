/-
Gradient lines with little energy in each window of time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.QuietWindows
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Decay

/-!
# Gradient lines with little energy in each window

## Main results

* `FurtherProofs.Orbifold.SliceTerm.exists_velocity_le_of_windows`: gradient lines.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (exists_integral_le_of_windows pathVelocity)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

namespace SliceTerm

variable (S : SliceTerm F)

/-- **Gradient lines with little energy in each window of length one are slow.** -/
theorem exists_velocity_le_of_windows [ConnectedSpace N] (hS : S.IsRegular) : ∃ ε > 0, ∃ δ > 0,
    ∃ C > 0, ∀ A a b, S.IsFlowLine (Ioo a b) A → (∀ t, a ≤ t → t + 1 ≤ b →
      ∫ s in t..(t + 1), ∫ x, ‖S.gradient (A s) x‖ ^ 2 ∂T.volume ≤ ε) →
        ∀ t ∈ Icc (a + 1) (b - 1), ∀ x,
          ‖S.gradient (A t) x‖ ≤ C * Real.exp (-δ * min (t - a) (b - t)) := by
  obtain ⟨ε, hε, δ, hδ, C, hC, h⟩ := S.exists_velocity_decay hS
  set e := min ε 1
  have he : 0 < e := lt_min hε one_pos
  obtain ⟨η, hη, hw⟩ := exists_integral_le_of_windows (δ := 2 * δ) (K := C ^ 2 * T.volume.real univ)
    (by positivity) (by positivity) (pow_pos he 2)
  refine ⟨η, hη, δ, hδ, C, hC, fun A a b hA hAw t ht x => ?_⟩
  have hab : a + 1 ≤ b := by linarith [ht.1, ht.2]
  let g (s : ℝ) : ℝ := ∫ x, ‖pathVelocity A s x‖ ^ 2 ∂T.volume
  have hv : Continuous fun p : ℝ × N => ‖pathVelocity A p.1 p.2‖ ^ 2 :=
    hA.isConnectionPath.velocity.isSmooth.continuous_norm.pow 2
  have hg : Continuous g := by
    simpa using continuous_parametric_integral_of_continuous (μ := T.volume)
      (f := fun s x => ‖pathVelocity A s x‖ ^ 2) hv isCompact_univ
  have hgA {c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
      ∫ s in Ioo c d, ∫ x, ‖S.gradient (A s) x‖ ^ 2 ∂T.volume = ∫ s in c..d, g s := by
    rw [(hA.mono (Ioo_subset_Ioo hac hdb)).integral_gradient_eq measurableSet_Ioo,
      intervalIntegral.integral_of_le hcd, integral_Ioc_eq_integral_Ioo]
  have hen : ∫ s in a..b, g s ≤ e ^ 2 := by
    refine hw g a b hg (fun s => integral_nonneg fun x => sq_nonneg _) hab (fun s h1 h2 => ?_)
      fun d hd hde s hs => ?_
    · rw [← hgA h1 (by linarith) h2, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith)]
      exact hAw s h1 h2
    · have h1 := h A a d e (hA.mono (Ioo_subset_Ioo_right hd.2)) he.le (min_le_left _ _)
        ((hgA le_rfl hd.1 hd.2).trans_le hde) s hs
      have h2 : s ∈ Ioo a b := ⟨by linarith [hs.1], by linarith [hs.2, hd.2]⟩
      refine (integral_mono ((hv.comp (Continuous.prodMk_right s)).integrable_of_hasCompactSupport
        (.of_compactSpace _)) (integrable_const ((C * e * Real.exp (-δ * min (s - a) (d - s))) ^ 2))
          fun x => ?_).trans_eq ?_
      · refine (congrArg (‖·‖ ^ 2) (hA.velocity_eq h2 x)).trans_le ?_
        rw [norm_neg]
        exact pow_le_pow_left₀ (norm_nonneg _) (h1 x) 2
      · rw [integral_const, smul_eq_mul, mul_pow, ← Real.exp_nat_mul]
        push_cast
        ring_nf
  refine (h A a b e hA he.le (min_le_left _ _)
    ((hgA le_rfl (by linarith) le_rfl).trans_le hen) t ht x).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le (min_le_right _ _))
    (Real.exp_pos _).le

end SliceTerm

end FurtherProofs.Orbifold
