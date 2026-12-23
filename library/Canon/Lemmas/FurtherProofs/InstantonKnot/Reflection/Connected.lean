/-
Diffeomorphisms of connected manifolds which keep the orientation of the frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.GeneralPosition
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Positive

/-!
# Orientations of connected manifolds

A diffeomorphism of connected manifolds with frames keeps the orientation everywhere if it does so
at one point.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.isPositive_of_preconnectedSpace`.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M}

section

variable (hj : ContMDiffOn I' I ∞ j j.source) (hj' : ContMDiffOn I I' ∞ j.symm j.target)
include hj hj'

/-- The matrix of a diffeomorphism in the frames is invertible. -/
private theorem exists_matrix {x : N} (hx : x ∈ j.source) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, B.det ≠ 0 ∧
      ∀ i, mfderiv I' I j x (T'.frame i x) = ∑ l, B i l • T.frame l (j x) := by
  obtain ⟨b, hb⟩ := T.exists_basis_eq_frame (j x)
  obtain ⟨b', hb'⟩ := T'.exists_basis_eq_frame x
  have h : IsLocalDiffeomorphAt I' I ∞ j x := ⟨⟨j.toPartialEquiv, j.open_source, j.open_target, hj,
    hj'⟩, hx, eqOn_refl _ _⟩
  let e := h.mfderivToContinuousLinearEquiv (by simp)
  refine ⟨(b.toMatrix (b'.map e.toLinearEquiv)).transpose, ?_, fun i => ?_⟩
  · rw [Matrix.det_transpose, ← Module.Basis.det_apply]
    exact (b.isUnit_det _).ne_zero
  · rw [← hb']
    refine (b.sum_repr (e (b' i))).symm.trans (Finset.sum_congr rfl fun l _ => ?_)
    rw [hb]
    rfl

/-- The determinant of the matrix in the frames does not change its sign near a point. -/
private theorem eventually_iff {x : N} (hx : x ∈ j.source) : ∀ᶠ y in 𝓝 x,
    ((∃ B : Matrix (Fin n) (Fin n) ℝ, 0 < B.det ∧
      ∀ i, mfderiv I' I j y (T'.frame i y) = ∑ l, B i l • T.frame l (j y)) ↔
    ∃ B : Matrix (Fin n) (Fin n) ℝ, 0 < B.det ∧
      ∀ i, mfderiv I' I j x (T'.frame i x) = ∑ l, B i l • T.frame l (j x)) := by
  set k := T.index (j x)
  set m := T'.index x
  have hk := T.mem_source_index (j x)
  have hm := T'.mem_source_index x
  let φ (y : N) : ℝ := (T'.pushMatrix T j k m (j y)).det
  have hφ {y : N} (hy : y ∈ j.source) (hyk : j y ∈ T.source k) {B : Matrix (Fin n) (Fin n) ℝ}
      (hB : ∀ i, mfderiv I' I j y (T'.frame i y) = ∑ l, B i l • T.frame l (j y)) : φ y = B.det := by
    rw [show φ y = _ from congrArg Matrix.det (pushMatrix_eq m hyk fun i =>
      (push_apply (T'.frame i) hy).trans (hB i)), Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, (Matrix.mem_specialOrthogonalGroup_iff.1 (T'.turn_mem m _)).2,
      (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k _)).2, one_mul, mul_one]
  have hiff {y : N} (hy : y ∈ j.source) (hyk : j y ∈ T.source k) :
      (∃ B : Matrix (Fin n) (Fin n) ℝ, 0 < B.det ∧
        ∀ i, mfderiv I' I j y (T'.frame i y) = ∑ l, B i l • T.frame l (j y)) ↔ 0 < φ y := by
    refine ⟨fun ⟨B, hB, h⟩ => (hφ hy hyk h).symm ▸ hB, fun h => ?_⟩
    obtain ⟨B, -, hB⟩ := exists_matrix (T := T) (T' := T') hj hj' hy
    exact ⟨B, hφ hy hyk hB ▸ h, hB⟩
  have h0 : φ x ≠ 0 := by
    obtain ⟨B, hB0, hB⟩ := exists_matrix (T := T) (T' := T') hj hj' hx
    exact (hφ hx hk hB).trans_ne hB0
  have hjx := (hj.contMDiffAt (j.open_source.mem_nhds hx)).continuousAt
  have hcont : ContinuousAt φ x := by
    have h1 (a b : Fin n) : ContinuousAt (fun y => T'.pushMatrix T j k m (j y) a b) x :=
      ContinuousAt.comp (g := fun y => T'.pushMatrix T j k m y a b)
        ((contMDiffOn_pushMatrix hj hj' k m a b).continuousOn.continuousAt
          (((j.isOpen_inter_preimage_symm (T'.isOpen_source m)).inter
            (T.isOpen_source k)).mem_nhds ⟨⟨j.map_source hx, by
              rw [mem_preimage, j.left_inv hx]; exact hm⟩, hk⟩)) hjx
    exact ContinuousAt.comp (g := fun A : Matrix (Fin n) (Fin n) ℝ => A.det)
      continuous_id.matrix_det.continuousAt
        (continuousAt_pi.2 fun a => continuousAt_pi.2 fun b => h1 a b)
  filter_upwards [j.open_source.mem_nhds hx, hjx.eventually ((T.isOpen_source k).mem_nhds hk),
    (hcont.mul (continuousAt_const (y := φ x))).eventually_const_lt (mul_self_pos.2 h0)]
      with y hy hyk h1
  rw [hiff hy hyk, hiff hx hk]
  exact pos_iff_pos_of_mul_pos h1

end

/-- **On a connected manifold** a diffeomorphism keeps the orientation of the frames if it does so
at one point. -/
theorem isPositive_of_preconnectedSpace [PreconnectedSpace N] (hj : ContMDiff I' I ∞ j)
    (hj' : ContMDiffOn I I' ∞ j.symm j.target) (hs : j.source = univ) {x₀ : N}
    (h : ∃ B : Matrix (Fin n) (Fin n) ℝ, 0 < B.det ∧
      ∀ i, mfderiv I' I j x₀ (T'.frame i x₀) = ∑ l, B i l • T.frame l (j x₀)) :
    T'.IsPositive T j := by
  refine ⟨hj.contMDiffOn, hj', fun x _ => ?_⟩
  have h1 := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    (eventually_iff (T := T) (T' := T') hj.contMDiffOn hj' (hs ▸ mem_univ x)).mono
      fun y hy => propext hy
  exact (h1.apply_eq_of_preconnectedSpace x x₀).mpr h

end FurtherProofs.InstantonKnot.MetricFrame
