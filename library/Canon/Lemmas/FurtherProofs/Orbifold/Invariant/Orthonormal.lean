/-
Metrics on orbifolds from bilinear forms which the moves keep.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.DenseIsometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Orthonormal
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.IsometryMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Invariant.Forms

/-!
# Riemannian metrics on orbifolds as bilinear forms

A Riemannian metric on an oriented orbifold is a smooth field of inner products on the manifold over
it which the moves keep.

## Main result

* `FurtherProofs.Orbifold.exists_isPositive_cover`: the orbifold with such a metric.
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.InstantonKnot (apply_sum_smul_sum_smul)
open FurtherProofs.InstantonKnot.MetricFrame (mfderiv_frame_eq_sum mfderiv_stretch_eq_iff)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ}

/-- **Invariant inner products give a metric on the orbifold**, with the orientation of the given
frames if the moves keep it. -/
theorem exists_isPositive_cover {T : InstantonKnot.MetricFrame I (Cover I X) n}
    {g : (y : Cover I X) → LinearMap.BilinForm ℝ (TangentSpace I y)}
    (hsymm : ∀ y (u v : TangentSpace I y), g y u v = g y v u)
    (hpos : ∀ y (v : TangentSpace I y), v ≠ 0 → 0 < g y v v)
    (hs : ∀ k i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => g y (T.gauge k i y) (T.gauge k j y))
      (T.source k))
    (hg : ∀ (m : Move I X) {y}, y ∈ (move m).source → ∀ u v : TangentSpace I y,
      g (move m y) (mfderiv I I (move m) y u) (mfderiv I I (move m) y v) = g y u v)
    (hd : ∀ (m : Move I X) {y}, y ∈ (move m).source → y ∈ regular →
      0 < (T.derivMatrix T (move m) y).det) :
    ∃ T' : MetricFrame I X n, T'.cover.IsPositive T (.refl (Cover I X)) ∧
      T'.cover.IsOrthonormal g := by
  obtain ⟨G, hG⟩ := T.exists_isOrthonormal_stretch hsymm hpos hs
  have hT (m : Move I X) : (T.stretch G).IsIsometry (T.stretch G) (move m) := by
    refine InstantonKnot.MetricFrame.isIsometry_of_dense dense_regular (contMDiffOn_move m)
      (contMDiffOn_move_symm m) fun y hy => ⟨_, hG.derivMatrix_mem hG (hg m hy.1) ?_,
        mfderiv_frame_eq_sum _ _ _ _⟩
    have h1 := congrArg Matrix.det (mfderiv_stretch_eq_iff.1
      (mfderiv_frame_eq_sum (T.stretch G) (T.stretch G) (move m) y))
    rw [Matrix.det_mul, Matrix.det_mul] at h1
    exact pos_of_mul_pos_left (h1.symm ▸ mul_pos (G.det_pos y) (hd m hy.1 hy.2))
      (G.det_pos _).le
  refine ⟨InvariantMetric.metricFrame hT, ((isPositive_coverFrame hT).trans
    (T.isPositive_stretch G)).of_eqOnSource (by simp), fun y i j => ?_⟩
  have h1 := apply_sum_smul_sum_smul (g y) (fun i => (T.stretch G).frame i y)
    (InvariantMetric.spin hT (base y) y) (InvariantMetric.spin hT (base y) y) i j
  rw [show Matrix.of (fun i j => g y ((T.stretch G).frame i y) ((T.stretch G).frame j y)) = 1 from
    Matrix.ext (hG y), mul_one, (Matrix.mem_orthogonalGroup_iff _ ℝ).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 (InvariantMetric.spin_mem hT _ y)).1] at h1
  exact h1

end FurtherProofs.Orbifold
