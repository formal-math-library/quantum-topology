/-
Exhaustions and slow cut-offs of an orbifold for another Riemannian metric.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cutoff
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Spaces
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Coclosed
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Spaces

/-!
# Exhaustions and slow cut-offs of an orbifold for another metric

Let two Riemannian metrics be equal off a compact set.  Exhaustions for one of them, and cut-offs
whose derivatives tend to zero in `L²` for one of them, are such functions for the other one.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsExhaustion.stretch`: exhaustions.
* `FurtherProofs.Orbifold.MetricFrame.IsSlowCutoff.stretch`: the cut-offs.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {G : T.Stretch}
  {K : Set X}

/-- The derivatives of functions along the new frames. -/
private theorem exists_abs_frameDeriv_le (hK : IsCompact K) (h : ∀ x ∉ K, G.toFun x = 1) :
    ∃ C : ℝ≥0, ∀ (f : X → ℝ) (x : X) (i : Fin n),
      |(T.stretch G).frameDeriv i f x| ≤ C * ∑ l, |T.frameDeriv l f x| := by
  obtain ⟨C, hC⟩ := G.exists_abs_le hK
  refine ⟨max 1 C.toNNReal, fun f x i => ?_⟩
  rw [frameDeriv_stretch, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [smul_eq_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  by_cases hx : x ∈ K
  · exact ((hC x hx i l).trans (Real.le_coe_toNNReal C)).trans
      (NNReal.coe_le_coe.2 (le_max_right _ _))
  · refine le_trans ?_ (NNReal.coe_le_coe.2 (le_max_left _ _))
    rw [h x hx, Matrix.one_apply]
    split_ifs <;> simp

/-- **Exhaustions for another metric** which is the same off a compact set. -/
theorem IsExhaustion.stretch {τ : X → ℝ} (hτ : T.IsExhaustion τ) (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) : (T.stretch G).IsExhaustion τ where
  contMDiff := hτ.contMDiff
  isCompact_le := hτ.isCompact_le
  exists_bound := by
    obtain ⟨B, hB⟩ := hτ.exists_bound
    obtain ⟨C, hC⟩ := exists_abs_frameDeriv_le hK h
    exact ⟨C * ∑ _ : Fin n, B, fun x i => (hC τ x i).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hB x l) C.coe_nonneg)⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]

/-- **Slow cut-offs for another metric** which is the same off a compact set. -/
theorem IsSlowCutoff.stretch {χ : ℕ → X → ℝ} (hχ : T.IsSlowCutoff χ) (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) : (T.stretch G).IsSlowCutoff χ where
  contMDiff := hχ.contMDiff
  hasCompactSupport := hχ.hasCompactSupport
  abs_le_one := hχ.abs_le_one
  tendsto := hχ.tendsto
  tendsto_deriv i := by
    obtain ⟨C, hC⟩ := exists_abs_frameDeriv_le hK h
    obtain ⟨v, hv, hν, -⟩ := G.exists_volume_le hK h
    have hm (m : ℕ) (l : Fin n) : AEStronglyMeasurable (T.frameDeriv l (χ m)) T.volume := by
      have h1 := (MetricBundle.isSmooth_trivial (T := T)).2 (hχ.contMDiff m)
      exact ((h1.stronglyMeasurable_deriv l).aestronglyMeasurable).congr
        (ae_of_all _ (MetricBundle.deriv_trivial l (χ m)))
    have h1 : Tendsto (fun m => C * (v * ∑ l, eLpNorm (T.frameDeriv l (χ m)) 2 T.volume))
        atTop (𝓝 0) := by
      have h2 := tendsto_finsetSum Finset.univ fun l _ => hχ.tendsto_deriv l
      rw [Finset.sum_const_zero] at h2
      simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul h2
        (Or.inr (ENNReal.coe_ne_top (r := v)))) (Or.inr (ENNReal.coe_ne_top (r := C)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun m => ?_
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := C)
      (g := ∑ l, fun x => ‖T.frameDeriv l (χ m) x‖) (ae_of_all _ fun x => ?_) 2).trans ?_
    · refine NNReal.coe_le_coe.1 ((hC (χ m) x i).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg))
      rw [Finset.sum_apply]
      exact Real.le_norm_self _
    · rw [ENNReal.smul_def, smul_eq_mul]
      refine mul_le_mul_right ((PropertyP.eLpNorm_le_mul_of_le_smul hν hv one_le_two _).trans
        (mul_le_mul_right ((eLpNorm_sum_le (fun l _ => (hm m l).norm) one_le_two).trans_eq ?_) _)) _
      simp only [eLpNorm_norm]

end FurtherProofs.Orbifold.MetricFrame
