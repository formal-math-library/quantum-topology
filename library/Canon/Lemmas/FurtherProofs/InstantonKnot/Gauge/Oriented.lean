/-
Frames which are positive for an orientation.
-/
import Canon.Lemmas.Gauge.KirkKlassen.FrameSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Positive

/-!
# Frames and orientations

The frames of a Riemannian manifold belong to an orientation if they are positive bases for it.
Then maps which preserve orientations are those whose matrices in the frames have positive
determinants.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.IsOriented`: the frames are positive.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsOriented.isPositive`: maps which preserve
  orientations.
-/

open scoped Manifold ContDiff
open Set Manifold Module

noncomputable section

namespace FurtherProofs.InstantonKnot

section

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]
  {o : _root_.Orientation ℝ V ι} {v : ι → V} (h : frameSign o v = 1)
include h

theorem exists_basis_of_frameSign_eq_one : ∃ b : Basis ι ℝ V, ⇑b = v ∧ b.orientation = o := by
  by_contra h1
  rw [frameSign, if_neg h1] at h
  norm_num at h

/-- Frames of the same orientation differ by matrices of positive determinant. -/
theorem exists_matrix_of_frameSign {w : ι → V} (h' : frameSign o w = 1) :
    ∃ B : Matrix ι ι ℝ, 0 < B.det ∧ ∀ i, v i = ∑ l, B i l • w l := by
  obtain ⟨b, rfl, hbo⟩ := exists_basis_of_frameSign_eq_one h
  obtain ⟨e, rfl, heo⟩ := exists_basis_of_frameSign_eq_one h'
  refine ⟨(e.toMatrix b).transpose, ?_, fun i => (e.sum_repr (b i)).symm⟩
  rw [Matrix.det_transpose, ← Basis.det_apply, ← Basis.orientation_eq_iff_det_pos, heo, hbo]

/-- Another frame of the same orientation. -/
theorem frameSign_sum_smul {R : Matrix ι ι ℝ} (hR : 0 < R.det) :
    frameSign o (fun i => ∑ l, R i l • v l) = 1 := by
  obtain ⟨b, rfl, rfl⟩ := exists_basis_of_frameSign_eq_one h
  have : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  have h1 := frameSign_comp_basis b.orientation b (Matrix.toLin b b R.transpose)
    (by rw [LinearMap.det_toLin, Matrix.det_transpose]; exact hR.ne')
  rw [LinearMap.det_toLin, Matrix.det_transpose, sign_pos hR, h] at h1
  refine Eq.trans (congrArg _ (funext fun i => ?_)) (h1.trans (by simp))
  exact (Matrix.toLin_self b b R.transpose i).symm

end

namespace MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- The frames are positive bases for the orientation `o`. -/
def IsOriented (T : MetricFrame I M n) (o : Manifold.Orientation I M) : Prop :=
  ∃ h : finrank ℝ E = n, ∀ x, frameSign (o.toFun x) (fun i => T.frame (Fin.cast h i) x) = 1

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' N} {j : OpenPartialHomeomorph N M}

/-- **Maps which preserve orientations.** -/
theorem IsOriented.isPositive (hT' : T'.IsOriented o') (hT : T.IsOriented o)
    (hj : ContMDiffOn I' I ∞ j j.source) (hj' : ContMDiffOn I I' ∞ j.symm j.target)
    (h : ∀ x ∈ j.source, o'.PreservesAt o j x) : T'.IsPositive T j := by
  obtain ⟨hn, h1⟩ := hT
  obtain ⟨hn', h1'⟩ := hT'
  refine ⟨hj, hj', fun x hx => ?_⟩
  subst hn
  exact exists_matrix_of_frameSign
    ((frameSign_mfderiv_of_preservesAt (h x hx) hn'.symm _).trans (h1' x)) (h1 (j x))

end MetricFrame

end FurtherProofs.InstantonKnot
