/-
Manifolds with a surface of cone angle `π` as oriented orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ExistsOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Comap
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeManifold
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.CoverOrientation
import Canon.Lemmas.FurtherProofs.Orbifold.Invariant.Frame

/-!
# Orientations of manifolds with a surface of cone angle `π`

The branched double covers of an oriented manifold are oriented.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.IsPositiveOver`: metric frames of the orbifold which are
  positive for the orientation of the manifold.

## Main result

* `FurtherProofs.Orbifold.ConeManifold.exists_det_pos`: frames of the manifold over the orbifold.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Type*}
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : ConeStructure J M} {n : ℕ}

/-- The frames of the orbifold are positive for the orientation which the metric frame `S` gives to
the manifold. -/
def MetricFrame.IsPositiveOver (T : MetricFrame 𝓘(ℝ, F) (ConeManifold D) n)
    (S : InstantonKnot.MetricFrame J M n) : Prop :=
  ∀ y ∈ (regular : Set (Cover 𝓘(ℝ, F) (ConeManifold D))),
    0 < (T.cover.derivMatrix S (proj : _ → ConeManifold D) y).det

/-- A manifold without points or of dimension `0` has metric frames. -/
private theorem nonempty_metricFrame {H N : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    (h : Nonempty N → n = 0 ∧ finrank ℝ F = 0) : Nonempty (InstantonKnot.MetricFrame I N n) :=
  ⟨{frame := fun _ _ => (0 : F)
    Index := Unit
    countable_index := inferInstance
    source _ := univ
    isOpen_source _ := isOpen_univ
    exists_mem_source x := ⟨(), mem_univ x⟩
    turn _ _ := 1
    turn_mem _ _ := one_mem _
    measurable_turn _ _ _ := measurable_const
    isLocalFrameOn _ :=
      { linearIndependent {x} _ := by
          obtain ⟨rfl, -⟩ := h ⟨x⟩
          exact linearIndependent_empty_type
        generating {x} _ v _ := by
          have := finrank_zero_iff.1 (h ⟨x⟩).2
          rw [show v = 0 from Subsingleton.elim (α := F) _ _]
          exact zero_mem _
        contMDiffOn i x _ := by
          obtain ⟨rfl, -⟩ := h ⟨x⟩
          exact i.elim0 } }⟩

namespace ConeManifold

/-- The regular points lie over the points off the submanifold. -/
theorem mem_regular_iff {y : Cover 𝓘(ℝ, F) (ConeManifold D)} :
    y ∈ regular ↔ (proj y : ConeManifold D) ∉ D.zeros := by
  refine Iff.trans ⟨fun hy => ?_, isSharp y⟩ ((isCoverAt y).exists_injOn_iff rfl)
  obtain ⟨W, hW, hyW, -, hi⟩ := exists_injOn_proj hy
  exact ⟨W, hW.mem_nhds hyW, hi⟩

/-- The projection is smooth. -/
theorem contMDiff_proj : ContMDiff (M' := M) 𝓘(ℝ, F) J ∞
    (proj : Cover 𝓘(ℝ, F) (ConeManifold D) → ConeManifold D) := fun y => by
  obtain ⟨k, w, hk, hw⟩ := isCoverAt y
  exact hw.eventually_contMDiffAt_proj.self_of_nhds

/-- An orientation of the manifold gives one of the manifold over the orbifold. -/
theorem exists_preservesAt (D : ConeStructure J M) (o : Manifold.Orientation J M) :
    ∃ o' : Manifold.Orientation 𝓘(ℝ, F) (Cover 𝓘(ℝ, F) (ConeManifold D)),
      ∀ y ∈ (regular : Set (Cover 𝓘(ℝ, F) (ConeManifold D))),
        o'.PreservesAt o (proj : _ → ConeManifold D) y := by
  let q : Cover 𝓘(ℝ, F) (ConeManifold D) → M := (proj : _ → ConeManifold D)
  refine exists_preservesAt_of_sq (p := q) o (contMDiff_proj.of_le (by simp)) dense_regular
    (fun y hy => ?_) fun x hx => ?_
  · obtain ⟨k, w, hk, hw⟩ := isCoverAt y
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, F) J ∞ q y := hw.isLocalDiffeomorphAt_proj rfl
      ((D.eventually_contMDiffAt hk).self_of_nhds.mdifferentiableAt (by simp))
      (mt (D.isEquationSystem.eq_zero_iff hk).1 (mem_regular_iff.1 hy))
    exact (h1.mfderivToContinuousLinearEquiv (by simp)).injective
  · obtain ⟨k, w, hk, hw⟩ := isCoverAt x
    have h0 : D.equation k (q x) = 0 := (D.isEquationSystem.eq_zero_iff hk).2
      (not_not.1 (mt mem_regular_iff.2 hx))
    refine ⟨w, D.equation k, hw.eventually_contMDiffAt.mono fun y hy => hy.of_le (by simp),
      (D.eventually_contMDiffAt hk).mono fun y hy => hy.of_le (by simp), hw.eventually_sq,
      D.surjective_mfderiv hk h0, hw.eq_zero, ?_, ?_⟩
    · have h1 : w x ^ 2 = D.equation k (q x) := hw.eventually_sq.self_of_nhds
      rwa [h0, sq_eq_zero_iff] at h1
    · filter_upwards [hw.eventually_sq, (contMDiff_proj x).continuousAt.eventually_mem
        ((D.isEquationSystem.isOpen k).mem_nhds hk)] with y h1 h2 hy h3
      rw [h3, zero_pow two_ne_zero] at h1
      exact mem_regular_iff.1 hy ((D.isEquationSystem.eq_zero_iff h2).1 h1.symm)

/-- **The manifold over the orbifold is oriented.** -/
theorem exists_det_pos (S : InstantonKnot.MetricFrame J M n) :
    ∃ T : InstantonKnot.MetricFrame 𝓘(ℝ, F) (Cover 𝓘(ℝ, F) (ConeManifold D)) n,
      ∀ y ∈ (regular : Set (Cover 𝓘(ℝ, F) (ConeManifold D))),
        0 < (T.derivMatrix S (proj : _ → ConeManifold D) y).det := by
  have hF (h : Nonempty M) : finrank ℝ F = n := by
    obtain ⟨x⟩ := h
    let b : Basis (Fin n) ℝ F := (S.isLocalFrameOn _).toBasisAt (S.mem_source_index x)
    simpa using finrank_eq_card_basis b
  by_cases h0 : Nonempty M ∧ 0 < n
  · let q : Cover 𝓘(ℝ, F) (ConeManifold D) → M := (proj : _ → ConeManifold D)
    obtain ⟨o, ho, hS⟩ := S.exists_orientation (hF h0.1)
    obtain ⟨o', ho'⟩ := exists_preservesAt D o
    obtain ⟨T, hT, hT'⟩ := InstantonKnot.MetricFrame.exists_isOriented o' (hF h0.1) h0.2
    subst ho
    refine ⟨T, fun y hy => ?_⟩
    have h1 : o'.PreservesAt o q y := ho' y hy
    obtain ⟨B, hB, hB'⟩ := InstantonKnot.exists_matrix_of_frameSign
      ((frameSign_mfderiv_of_preservesAt h1 rfl _).trans (hT' y)) (hS (q y))
    rwa [show T.derivMatrix S q y = B from S.eq_of_sum_smul_frame_eq fun i =>
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T S q y i).symm.trans (hB' i)]
  · have h1 (h : Nonempty M) : n = 0 := by
      by_contra h2
      exact h0 ⟨h, Nat.pos_of_ne_zero h2⟩
    obtain ⟨T⟩ := nonempty_metricFrame (n := n) (F := F) (I := 𝓘(ℝ, F))
      (N := Cover 𝓘(ℝ, F) (ConeManifold D)) fun ⟨y⟩ =>
        have h : Nonempty M := ⟨(proj y : ConeManifold D)⟩
        ⟨h1 h, (hF h).trans (h1 h)⟩
    refine ⟨T, fun y _ => ?_⟩
    obtain rfl := h1 ⟨(proj y : ConeManifold D)⟩
    simp

end ConeManifold

end FurtherProofs.Orbifold
