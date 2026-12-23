/-
Constant multiples of a metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Bracket
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Family

/-!
# Homotheties

All lengths on a Riemannian manifold are divided by the same number.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.homothety`: the new metric.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.isSmoothFamily_homothety`: these metrics are a family.
* `FurtherProofs.InstantonKnot.MetricFrame.IsParallel.stretch_homothety`: a parallel frame stays
  parallel.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} (T : MetricFrame I M n)

/-- The metric for which all lengths are divided by `exp r`. -/
def homothety (r : ℝ) : T.Stretch where
  toFun _ := Real.exp r • 1
  det_pos _ := by simp [Real.exp_pos]
  contMDiffOn k i j := by simpa [T.turn_mul_transpose] using contMDiffOn_const

theorem isSmoothFamily_homothety : IsSmoothFamily T.homothety := fun k i j => by
  have h (z : ℝ × M) : (T.homothety z.1).turned k z.2 i j =
      Real.exp z.1 * (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    simp [Stretch.turned, homothety, T.turn_mul_transpose]
  simp only [h]
  exact ((Real.contDiff_exp.contMDiff.comp contMDiff_fst).mul contMDiff_const).contMDiffOn

variable {T}

/-- **A parallel frame** is parallel for the other metrics, too. -/
theorem IsParallel.stretch_homothety [CompleteSpace E] (hT : T.IsParallel) (r : ℝ) :
    (T.stretch (T.homothety r)).IsParallel where
  turn := hT.turn
  connection := fun {k : T.Index} {x} (hk : x ∈ T.source k) i => by
    have h0 (a j m : Fin n) : T.leviCivita k a j m x = 0 := by
      simp [← T.sum_turn_mul_connection, hT.connection hk]
    have h1 (i j m : Fin n) : (T.stretch (T.homothety r)).bracket k i j m x = 0 := by
      rw [bracket_stretch (T := T) (f := fun _ _ => Real.exp r) (fun y _ => gauge_stretch
        (Matrix.smul_one_eq_diagonal _) fun _ _ => mul_comm _ _) hk (fun _ => Real.exp_ne_zero r)
        (fun _ => mdifferentiableAt_const), ← T.leviCivita_sub, h0, h0]
      simp [frameDeriv_fun_const]
    ext j m
    refine Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ ?_
    show (_ - _ + _) / 2 = (0 : ℝ)
    rw [h1, h1, h1, sub_zero, add_zero, zero_div]

end FurtherProofs.InstantonKnot.MetricFrame
