/-
Hadamard's lemma for analytic functions.
-/
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Hadamard's lemma for analytic functions

An analytic function differs from its value at a point `x` by the value at `y - x` of a linear
form that depends analytically on `y`: leave out the first term of the power series and take one
argument out of each of the others.

## Main result

* `FurtherTheory.Faithful.exists_eq_add_apply_sub`.
-/

open Filter Topology

namespace FurtherTheory.Faithful

/-- **Hadamard's lemma for analytic functions.** -/
theorem exists_eq_add_apply_sub {𝕜 V W : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [CompleteSpace W] {f : V → W} {x : V} (hf : AnalyticAt 𝕜 f x) :
    ∃ G : V → V →L[𝕜] W, AnalyticAt 𝕜 G x ∧ G x = fderiv 𝕜 f x ∧
      ∀ᶠ y in 𝓝 x, f y = f x + G y (y - x) := by
  obtain ⟨p, r, hp⟩ := hf
  have hr : r ≤ p.shift.radius := by
    rw [FormalMultilinearSeries.radius_shift]
    exact hp.r_le
  have hG := (p.shift.hasFPowerSeriesOnBall (hp.r_pos.trans_le hr)).comp_sub x
  rw [zero_add] at hG
  have hev : f =ᶠ[𝓝 x] fun y => f x + p.shift.sum (y - x) (y - x) := by
    filter_upwards [Metric.eball_mem_nhds x hp.r_pos] with y hy
    have hv : y - x ∈ Metric.eball (0 : V) r := by
      simpa [Metric.mem_eball, edist_eq_enorm_sub] using hy
    have h1 := hp.hasSum hv
    have h2 := (ContinuousLinearMap.apply 𝕜 W (y - x)).hasSum
      (p.shift.hasSum (Metric.eball_subset_eball hr hv))
    have h3 : ∀ n, ContinuousLinearMap.apply 𝕜 W (y - x) (p.shift n fun _ => y - x) =
        p (n + 1) fun _ => y - x := fun n => by
      refine (ContinuousMultilinearMap.curryRight_apply _ _ _).trans
        (congrArg _ (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) i
      · exact Fin.snoc_last _ _
      · exact Fin.snoc_castSucc _ _ _
    simp only [h3] at h2
    rw [add_sub_cancel] at h1
    rw [h1.unique h2.zero_add, hp.coeff_zero]
    rfl
  refine ⟨fun y => p.shift.sum (y - x), hG.analyticAt, ?_, hev⟩
  have h1 := hG.analyticAt.differentiableAt.hasFDerivAt.clm_apply
    ((hasFDerivAt_id x).sub_const x)
  rw [hev.fderiv_eq]
  refine Eq.trans ?_ (h1.const_add (f x)).fderiv.symm
  ext v
  simp

end FurtherTheory.Faithful
