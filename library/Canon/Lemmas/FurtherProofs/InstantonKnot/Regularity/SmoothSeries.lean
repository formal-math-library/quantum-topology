/-
Series of smooth functions on an open set.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.MultilinearExtension
import Canon.Lemmas.Geometry.Manifold.JetBundle.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Series of smooth functions

A series of smooth functions on an open set of a normed space is smooth if the derivatives of each
order along lines have summable bounds near each point.  For the other derivatives are combinations
of these.  The series is differentiated term by term.

## Main results

* `FurtherProofs.InstantonKnot.contDiffOn_tsum_of_diagonal`: the sum is smooth.
* `FurtherProofs.InstantonKnot.hasSum_iteratedFDeriv_of_diagonal`: its derivatives.
* `FurtherProofs.InstantonKnot.hasSum_iteratedDeriv`: functions of one variable.
-/

open scoped ContDiff ENNReal Topology
open Set Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

section Series

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {O : Set Z} {g : ℕ → Z → V}
  (hO : IsOpen O) (hg : ∀ i, ContDiffOn ℝ ∞ (g i) O)
  (h : ∀ m : ℕ, ∀ z ∈ O, ∃ c : ℕ → ℝ, Summable c ∧ ∀ᶠ y in 𝓝 z, ∀ i, ∀ w : Z, ‖w‖ ≤ 1 →
    ‖iteratedFDeriv ℝ m (g i) y fun _ => w‖ ≤ c i)
include hO hg h

omit [CompleteSpace V] in
private theorem exists_ball (m : ℕ) {z : Z} (hz : z ∈ O) : ∃ r > 0, Metric.ball z r ⊆ O ∧
    ∃ c : ℕ → ℝ, Summable c ∧ ∀ i, ∀ y ∈ Metric.ball z r, ‖iteratedFDeriv ℝ m (g i) y‖ ≤ c i := by
  obtain ⟨c, hc, hle⟩ := h m z hz
  obtain ⟨C, hC0, hC⟩ := FarTopology.InstantonClosed.exists_norm_le_of_diagonal m
  obtain ⟨r, hr, hrO⟩ := Metric.eventually_nhds_iff_ball.1 (hle.and (hO.mem_nhds hz))
  refine ⟨r, hr, fun y hy => (hrO y hy).2, fun i => C * c i, hc.mul_left C, fun i y hy => ?_⟩
  have h0 : 0 ≤ c i := (norm_nonneg _).trans ((hrO y hy).1 i 0 (by simp))
  exact ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hC0 h0)
    (hC (iteratedFDeriv ℝ m (g i) y).toMultilinearMap (c i) (fun σ v =>
      Manifold.JetSpace.iteratedFDeriv_comp_perm (((hg i).contDiffAt
        (hO.mem_nhds (hrO y hy).2)).of_le (mod_cast le_top)) σ v) ((hrO y hy).1 i))

private theorem hasFDerivAt_tsum (m : ℕ) {z : Z} (hz : z ∈ O) :
    HasFDerivAt (fun y => ∑' i, iteratedFDeriv ℝ m (g i) y)
      (∑' i, iteratedFDeriv ℝ (m + 1) (g i) z).curryLeft z := by
  obtain ⟨r, hr, hrO, c, hc, hle⟩ := exists_ball hO hg h (m + 1) hz
  obtain ⟨r', hr', -, c', hc', hle'⟩ := exists_ball hO hg h m hz
  have h1 := hasFDerivAt_tsum_of_isPreconnected (f := fun i => iteratedFDeriv ℝ m (g i))
    (f' := fun i y => (iteratedFDeriv ℝ (m + 1) (g i) y).curryLeft) hc Metric.isOpen_ball
    (convex_ball z r).isPreconnected (fun i y hy => ?_)
    (fun i y hy => (ContinuousMultilinearMap.curryLeft_norm _).trans_le (hle i y hy))
    (Metric.mem_ball_self hr)
    (.of_norm_bounded hc' fun i => hle' i z (Metric.mem_ball_self hr')) (Metric.mem_ball_self hr)
  · refine h1.congr_fderiv ?_
    exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Z)
      V).toContinuousLinearEquiv.map_tsum).symm
  · have h2 := ((((hg i).contDiffAt (hO.mem_nhds (hrO hy))).differentiableAt_iteratedFDeriv
      (m := m) (mod_cast ENat.natCast_lt_top m))).hasFDerivAt
    rwa [fderiv_iteratedFDeriv] at h2

private theorem hasFTaylorSeriesUpToOn_tsum : HasFTaylorSeriesUpToOn ∞ (fun z => ∑' i, g i z)
    (fun z m => ∑' i, iteratedFDeriv ℝ m (g i) z) O where
  zero_eq _ _ := (continuousMultilinearCurryFin0 ℝ Z V).toContinuousLinearEquiv.map_tsum
  fderivWithin m _ _ hz := (hasFDerivAt_tsum hO hg h m hz).hasFDerivWithinAt
  cont m _ _ hz := (hasFDerivAt_tsum hO hg h m hz).continuousAt.continuousWithinAt

/-- **Series of smooth functions**, whose derivatives along lines have summable bounds near each
point. -/
theorem contDiffOn_tsum_of_diagonal : ContDiffOn ℝ ∞ (fun z => ∑' i, g i z) O :=
  (hasFTaylorSeriesUpToOn_tsum hO hg h).contDiffOn

/-- The series is differentiated term by term. -/
theorem hasSum_iteratedFDeriv_of_diagonal (m : ℕ) {z : Z} (hz : z ∈ O) :
    HasSum (fun i => iteratedFDeriv ℝ m (g i) z)
      (iteratedFDeriv ℝ m (fun z => ∑' i, g i z) z) := by
  obtain ⟨r, hr, -, c, hc, hle⟩ := exists_ball hO hg h m hz
  rw [← iteratedFDerivWithin_of_isOpen m hO hz,
    ← (hasFTaylorSeriesUpToOn_tsum hO hg h).eq_iteratedFDerivWithin_of_uniqueDiffOn
      (mod_cast le_top) hO.uniqueDiffOn hz]
  exact (Summable.of_norm_bounded hc fun i => hle i z (Metric.mem_ball_self hr)).hasSum

end Series

/-- **Series of smooth functions of one variable** are differentiated term by term. -/
theorem hasSum_iteratedDeriv {g : ℕ → ℝ → V} (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (h : ∀ (m : ℕ) (s : ℝ), ∃ c : ℕ → ℝ≥0∞, ∑' i, c i ≠ ⊤ ∧
      ∀ᶠ r in 𝓝 s, ∀ i, ‖iteratedDeriv m (g i) r‖ₑ ≤ c i) (m : ℕ) (s : ℝ) :
    HasSum (fun i => iteratedDeriv m (g i) s) (iteratedDeriv m (fun r => ∑' i, g i r) s) := by
  have h1 := hasSum_iteratedFDeriv_of_diagonal isOpen_univ (fun i => (hg i).contDiffOn)
    (fun m s _ => ?_) m (mem_univ s)
  · simp only [iteratedDeriv_eq_iteratedFDeriv]
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => ℝ) V fun _ => 1).hasSum h1
  · obtain ⟨c, hc, hle⟩ := h m s
    refine ⟨fun i => (c i).toReal, ENNReal.summable_toReal hc, hle.mono fun r hr i w hw => ?_⟩
    refine (ContinuousMultilinearMap.unit_le_opNorm _ ((pi_norm_const_le w).trans hw)).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← toReal_enorm]
    exact ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top hc i) (hr i)

end FurtherProofs.InstantonKnot
