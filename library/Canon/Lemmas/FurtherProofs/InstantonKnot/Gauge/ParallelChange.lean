/-
Parallel sections for connections which are near each other.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.MeanValue
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Monodromy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.GapTransform

/-!
# Parallel sections for connections which are near each other

The inner product of parallel sections for two connections changes at most by a multiple of the
distance of the connections.  So parallel sections have constant length.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsParallelAlong.norm_eq`: the length.
* `FurtherProofs.InstantonKnot.MetricFrame.exists_abs_inner_sub_le`: the inner product.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The derivative of the inner product with a parallel section. -/
theorem MetricBundle.IsParallelAt.norm_gradient_inner_le {F : MetricBundle T V} {s g : N → V}
    {x : N} (hs : F.IsParallelAt s x) (hg : F.IsDiffAt g x) :
    MDifferentiableAt I 𝓘(ℝ) (fun y => ⟪g y, s y⟫) x ∧
      ‖(MetricBundle.trivial T ℝ).gradient (fun y => ⟪g y, s y⟫) x‖ ≤ ‖F.gradient g x‖ * ‖s x‖ := by
  refine ⟨isDiffAt_trivial.1 (F.isParallelPairing_inner.isDiffAt hg hs.1.isDiffAt), ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := F.isParallelPairing_inner.deriv hg hs.1.isDiffAt i
  have h2 : F.deriv i s x = 0 := congrArg (fun a : PiLp 2 fun _ : Fin n => V => a i) hs.2
  rw [h2, map_zero, add_zero] at h1
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((congrArg norm h1).trans_le (norm_inner_le_norm _ _)) 2

variable [FiniteDimensional ℝ E]

/-- The covariant derivative of a connection is that of the homomorphisms from the bundle with this
connection to itself. -/
theorem QuaternionBundle.gradient_between_self {F : QuaternionBundle T}
    {A : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A) (f : N → ℍ[ℝ]) :
    (F.between hA hA).gradient f = F.covForm A f := by
  rw [gradient_between]
  ext y i : 2
  exact add_sub_assoc _ _ _

variable [I.Boundaryless] {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f : X → N}

/-- **Parallel sections have constant length.** -/
theorem MetricBundle.IsParallelAlong.norm_eq {F : MetricBundle T V} {u : X → V}
    (hu : F.IsParallelAlong f u) (hf : IsLocalHomeomorph f) (x y : X) : ‖u x‖ = ‖u y‖ := by
  obtain ⟨D, -, h⟩ := T.exists_abs_sub_le_along hf ((finite_singleton y).insert x).isCompact
  have h1 := h (fun x => ⟪u x, u x⟫) 0 (fun x => ?_) x (by simp) y (by simp)
  · rw [mul_zero, abs_nonpos_iff, sub_eq_zero, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  · obtain ⟨s, hs, hus⟩ := hu x
    have h2 := hs.self_of_nhds.norm_gradient_inner_le hs.self_of_nhds.1.isDiffAt
    rw [hs.self_of_nhds.2, norm_zero, zero_mul] at h2
    exact ⟨fun y => ⟪s y, s y⟫, hus.mono fun z hz => by rw [hz], h2⟩

/-- **Parallel sections for two connections**: their inner product changes at most by a multiple of
the distance of the connections. -/
theorem MetricFrame.exists_abs_inner_sub_le (T : MetricFrame I N n) (hf : IsLocalHomeomorph f)
    {K : Set X} (hK : IsCompact K) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (F : QuaternionBundle T)
      (A B : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (hA : F.IsConnection A) (hB : F.IsConnection B)
      (u v : X → ℍ[ℝ]) (m : ℝ), (F.between hA hA).IsParallelAlong f u →
        (F.between hB hB).IsParallelAlong f v → (∀ x, ‖A (f x) - B (f x)‖ ≤ m) →
          ∀ x ∈ K, ∀ y ∈ K, |⟪u x, v x⟫ - ⟪u y, v y⟫| ≤ D * (m * (‖u x‖ * ‖v x‖)) := by
  obtain ⟨D, hD, h⟩ := T.exists_abs_sub_le_along hf hK
  refine ⟨2 * D, by positivity, fun F A B hA hB u v m hu hv hm x hx y hy => ?_⟩
  refine (h (fun x => ⟪u x, v x⟫) (2 * (m * (‖u x‖ * ‖v x‖))) (fun z => ?_) x hx y hy).trans_eq
    (by ring)
  obtain ⟨s, hs, hus⟩ := hu z
  obtain ⟨t, ht, hvt⟩ := hv z
  have h1 := hs.self_of_nhds
  have h2 := ht.self_of_nhds.norm_gradient_inner_le (g := s) h1.1.isDiffAt
  refine ⟨fun y => ⟪s y, t y⟫, ?_, h2.1, h2.2.trans ?_⟩
  · filter_upwards [hus, hvt] with w hw hw'
    rw [hw, hw']
  · have h3 := QuaternionBundle.norm_covForm_sub_le (F := F) A B s (f z)
    rw [← QuaternionBundle.gradient_between_self hA, h1.2, sub_zero,
      ← QuaternionBundle.gradient_between_self hB] at h3
    have h4 : ‖s (f z)‖ = ‖u x‖ := hus.self_of_nhds ▸ hu.norm_eq hf z x
    have h5 : ‖t (f z)‖ = ‖v x‖ := hvt.self_of_nhds ▸ hv.norm_eq hf z x
    rw [h4, norm_sub_rev] at h3
    rw [h5]
    calc _ ≤ 2 * (m * ‖u x‖) * ‖v x‖ := by
          refine mul_le_mul_of_nonneg_right (h3.trans ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hm z) (norm_nonneg _))
            zero_le_two
      _ = _ := by ring

end FurtherProofs.InstantonKnot
