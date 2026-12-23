/-
Constants on manifolds with a long neck which do not depend on its length.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Field
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Weitzenbock
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Piece
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.LongNeck

/-!
# Constants on long necks

A manifold with a long neck looks near each point like one of its halves, which are parts of
manifolds that do not depend on the length of the neck.  So constants of local estimates serve all
lengths.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.isSobolevPiece`: the inequality of Sobolev.
* `FurtherProofs.InstantonKnot.LongNeck.isCurvatureBound`: bounds of the curvature.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold
open FurtherProofs.PropertyP (IsSobolevPiece twoPartsConst)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H'' R] [IsManifold I'' ∞ R] {n : ℕ} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
  {T : MetricFrame I M n} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n}

section Curvature

variable [BoundarylessManifold I' L] [T2Space L] [BoundarylessManifold I'' R] [T2Space R]
  {T₁ : MetricFrame I M n} {T₁' : MetricFrame I' L n} {T₁'' : MetricFrame I'' R n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T₁ V} {F' : MetricBundle T₁' V} {F'' : MetricBundle T₁'' V} {N : ℝ}

/-- A bound of the curvature holds where the bundle is identified with another one. -/
private theorem norm_extDeriv_le {j : OpenPartialHomeomorph L M} (hj : F'.IsIdentification F j)
    (h : F'.IsCurvatureBound N) {u : M → V} (hu : F.IsSmooth u) (i m : Fin n) {y : M}
    (hy : y ∈ j.target) : ‖F.extDeriv (F.gradient u) i m y‖ ≤ N * ‖u y‖ := by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨j.symm y, j.map_target hy, j.right_inv hy⟩
  obtain ⟨v, hv, h1⟩ := F'.exists_read_eventuallyEq (T₁'.mem_source_index x)
    (F'.turn (T₁'.index x) x (u (j x)))
  have h2 : v x = u (j x) := (F'.turn (T₁'.index x) x).injective h1.self_of_nhds
  rw [MetricBundle.extDeriv_gradient (hu.isSmoothAt _), ← hj.curvatureMap_eq hx, ← h2,
    ← MetricBundle.extDeriv_gradient (hv.isSmoothAt x)]
  exact h.norm_extDeriv_le v hv i m x

/-- **The curvature on long necks** is that on the halves, also for other metrics. -/
theorem LongNeck.isCurvatureBound (X : LongNeck T' s T'' s' T r)
    (hF' : F'.IsIdentification F X.left) (hF'' : F''.IsIdentification F X.right)
    (h' : F'.IsCurvatureBound N) (h'' : F''.IsCurvatureBound N) : F.IsCurvatureBound N where
  nonneg := h'.nonneg
  norm_extDeriv_le u hu i m y := by
    rcases lt_or_ge (X.time y) r with h | h
    · exact norm_extDeriv_le hF' h' hu i m (X.isNeckHalf_left.target_eq ▸ h)
    · refine norm_extDeriv_le hF'' h'' hu i m (X.isNeckHalf_right.target_eq ▸ ?_)
      exact (neg_nonpos.2 (X.pos.le.trans h)).trans_lt X.pos

end Curvature

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L] [T2Space L]
  [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R] [BorelSpace R] [T2Space R]

/-- **The inequality of Sobolev on long necks**: one constant for all lengths. -/
theorem LongNeck.isSobolevPiece (X : LongNeck T' s T'' s' T r) (hr : 1 < r) {C : ℝ≥0}
    (hL : IsSobolevPiece I' T'.frame univ C) (hR : IsSobolevPiece I'' T''.frame univ C) :
    IsSobolevPiece I T.frame univ (twoPartsConst n 1 C) := by
  have h := IsSobolevPiece.of_two_parts T.isMeasurableFrame X.isNeckTime.contMDiff (D := 1) (C := C)
    (fun x i => ?_) ?_ ?_
  · rwa [Fintype.card_fin] at h
  · exact (sq_le_one_iff_abs_le_one _).1 ((Finset.single_le_sum
      (fun i _ => sq_nonneg (frameDeriv T.frame i X.time x)) (Finset.mem_univ i)).trans
        (X.isNeckTime.sum_sq_frameDeriv_le x))
  · refine (X.isNeckHalf_left.toIsIdentification.symm.isSobolevPiece hL).mono (fun x hx => ?_)
      le_rfl
    rw [preimage_univ, inter_univ, OpenPartialHomeomorph.symm_source, X.isNeckHalf_left.target_eq]
    exact lt_of_le_of_lt hx hr
  · refine (X.isNeckHalf_right.toIsIdentification.symm.isSobolevPiece hR).mono (fun x hx => ?_)
      le_rfl
    rw [preimage_univ, inter_univ, OpenPartialHomeomorph.symm_source, X.isNeckHalf_right.target_eq]
    exact lt_of_le_of_lt (neg_le.1 hx) hr

end FurtherProofs.InstantonKnot
