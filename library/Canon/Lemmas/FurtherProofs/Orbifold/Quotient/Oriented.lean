/-
Metrics on quotients of oriented manifolds by finite groups.
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.InvariantMetric
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Frame

/-!
# Metrics on quotients of oriented manifolds

Let a manifold be the quotient of an oriented manifold by a finite group, such that the projection
keeps the orientation at the regular points.  Then the group keeps the orientation, and an invariant
metric has positive frames over the quotient.

## Main result

* `FurtherProofs.Orbifold.IsFiniteQuotient.exists_isOver`: the metric.
-/

open scoped Manifold ContDiff
open Set Module

namespace FurtherProofs.Orbifold.IsFiniteQuotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {N : Type} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N] {n : ℕ} {G : Type} [Group G] [Finite G]
  [MulAction G N] [MeasurableSpace N] [BorelSpace N] {p : N → M} {o : Manifold.Orientation I M}
  {o' : Manifold.Orientation I N}

/-- The frames of the quotient are positive for an orientation which the projection carries to that
of the quotient. -/
private theorem isOver_metricFrame {h : IsFiniteQuotient I G p}
    {T : InstantonKnot.MetricFrame I N n} (hT : ∀ g, T.IsIsometry T (h.move g))
    (hT' : T.IsOriented o')
    (hp : ∀ y : N, (∀ g : G, g • y = y → g = 1) → o'.PreservesAt o p y) :
    letI := h.orbifoldSpace
    (metricFrame hT).IsOver o := by
  obtain ⟨rfl, h1⟩ := hT'
  let _ := h.orbifoldSpace
  refine ⟨rfl, fun (y : N) hy => ?_⟩
  have h2 : 0 < (spin hT (h.base y) y).det := by
    rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (spin_mem hT _ y)).2]
    exact one_pos
  exact (Manifold.frameSign_mfderiv_of_preservesAt (hp y hy) rfl _).trans
    (InstantonKnot.frameSign_sum_smul (h1 y) h2)

variable [I.Boundaryless]

/-- **Invariant metrics** on oriented manifolds have positive frames over the quotient. -/
theorem exists_isOver (h : IsFiniteQuotient I G p)
    (hp : ∀ y : N, (∀ g : G, g • y = y → g = 1) → MDifferentiableAt I I p y ∧ o'.PreservesAt o p y)
    (hn : finrank ℝ E = n) (h0 : 0 < n) :
    ∃ (T : InstantonKnot.MetricFrame I N n) (hT : ∀ g, T.IsIsometry T (h.move g)),
      letI := h.orbifoldSpace
      (metricFrame hT).IsOver o := by
  suffices ho : ∀ g : G, o'.Preserves o' (g • · : N → N) by
    obtain ⟨T, hT', hT⟩ := exists_forall_isIsometry h o' ho hn h0
    exact ⟨T, hT, isOver_metricFrame hT hT' fun y hy => (hp y hy).2⟩
  intro g y
  let e : N ≃ₘ^∞⟮I, I⟯ N := ⟨MulAction.toPerm g, h.contMDiff_smul g, h.contMDiff_smul g⁻¹⟩
  let _ := h.orbifoldSpace
  refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    (e.isLocalDiffeomorph y) (closure_mono (fun z hz => ?_)
      (OrbifoldSpace.dense_regular (I := I) (X := M) y))
  have h1 := hp (g • z) ((OrbifoldSpace.move_mem_regular_iff (I := I) (X := M) g (mem_univ z)).2 hz)
  exact h1.2.of_comp_left ((hp z hz).2.congr_of_eventuallyEq
    (.of_forall fun y => h.eq_iff.2 ⟨g, rfl⟩)) h1.1
      ((h.contMDiff_smul g).mdifferentiable (by simp) z)

end FurtherProofs.Orbifold.IsFiniteQuotient
