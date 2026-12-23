/-
Sections over a cylinder as paths of sections over the slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.SmoothSection

/-!
# Sections over a cylinder as paths

A smooth section over the cylinder of a closed manifold is a differentiable path in the inner
product space of the smooth sections over the slice.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.IsSmooth.path`: the path.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsSmooth.hasDerivAt_path`: its derivative.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {F : MetricBundle T V} {u : ℝ × N → V}

namespace MetricBundle

/-- A section over the slice as one over the cylinder. -/
theorem IsSmooth.comp_snd {f : N → V} (hf : F.IsSmooth f) : F.cylinder.IsSmooth fun p => f p.2 :=
  fun k => (hf k).comp contMDiff_snd.contMDiffOn fun _ hp => hp

variable [FiniteDimensional ℝ V]

/-- Sections on neighbouring slices are close. -/
theorem IsSmooth.eventually_norm_sub_le [CompactSpace N] (hu : F.cylinder.IsSmooth u) (t : ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in 𝓝 t, ∀ y, ‖u (s, y) - u (t, y)‖ ≤ ε := by
  have h1 : ∀ᶠ s in 𝓝 t, ∀ y ∈ (univ : Set N), ‖u (s, y) - u (t, y)‖ ≤ ε := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    exact (hu.sub (hu.slice t).comp_snd).continuous_norm.continuousAt.eventually_le_const (by simpa)
  exact h1.mono fun s hs y => hs y (mem_univ y)

variable [FiniteDimensional ℝ E]

/-- The derivative of a smooth section in the direction of the line is smooth. -/
theorem IsSmooth.cylinder_deriv_zero (hu : F.cylinder.IsSmooth u) :
    F.cylinder.IsSmooth (F.cylinder.deriv 0 u) := fun k => by
  refine (hu.contMDiffOn_deriv k 0).congr fun p _ => ?_
  rw [Fin.sum_univ_succ]
  simp [MetricFrame.cylinder, read]

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]

/-- A section over the cylinder as a path of sections over the slice. -/
def IsSmooth.path (hu : F.cylinder.IsSmooth u) (t : ℝ) : SmoothSection F :=
  .mk F (fun y => u (t, y)) (hu.slice t)

@[simp]
theorem IsSmooth.path_apply (hu : F.cylinder.IsSmooth u) (t : ℝ) (y : N) : hu.path t y = u (t, y) :=
  rfl

end MetricBundle

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [I.Boundaryless] [T2Space N] [CompactSpace N]

/-- The norm of a section is bounded by its values. -/
theorem SmoothSection.exists_norm_le (F : MetricBundle T V) : ∃ C, 0 < C ∧
    ∀ (v : SmoothSection F) (c : ℝ), 0 ≤ c → (∀ y, ‖v y‖ ≤ c) → ‖v‖ ≤ C * c := by
  borelize N
  refine ⟨√(T.volume.real univ) + 1, by positivity, fun v c hc h => ?_⟩
  have h1 : ‖v‖ ^ 2 ≤ T.volume.real univ * c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, SmoothSection.inner_def]
    refine (integral_mono_of_nonneg (ae_of_all _ fun y => real_inner_self_nonneg)
      (integrable_const (c ^ 2)) (ae_of_all _ fun y => ?_)).trans_eq (by simp)
    simpa using pow_le_pow_left₀ (norm_nonneg _) (h y) 2
  refine (Real.le_sqrt_of_sq_le h1).trans ?_
  rw [Real.sqrt_mul measureReal_nonneg, Real.sqrt_sq hc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hc

/-- **The derivative of the path.** -/
theorem MetricBundle.IsSmooth.hasDerivAt_path (hu : F.cylinder.IsSmooth u) (t : ℝ) :
    HasDerivAt hu.path (hu.cylinder_deriv_zero.path t) t := by
  obtain ⟨C, hC, hCv⟩ := SmoothSection.exists_norm_le F
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.1
    (hu.cylinder_deriv_zero.eventually_norm_sub_le t (div_pos hε hC))
  filter_upwards [Metric.ball_mem_nhds t hδ] with r hr
  refine (hCv _ (ε / C * ‖r - t‖) (by positivity) fun y => ?_).trans_eq (by field_simp)
  have h1 := (convex_ball t δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => u (s, y) - s • F.cylinder.deriv 0 u (t, y))
    (fun s hs => ((hasDerivAt_cylinder (hu.isDiffAt (s, y))).sub
      ((hasDerivAt_id s).smul_const _)).hasDerivWithinAt)
    (fun s hs => by simpa using hδs s hs y) (Metric.mem_ball_self hδ) hr
  refine le_of_eq_of_le (congrArg norm ?_) h1
  show u (r, y) - u (t, y) - (r - t) • F.cylinder.deriv 0 u (t, y) = _
  rw [sub_smul]
  abel

end FurtherProofs.InstantonKnot
