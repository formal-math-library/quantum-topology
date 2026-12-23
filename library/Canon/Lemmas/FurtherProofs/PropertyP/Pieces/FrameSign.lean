/-
Local diffeomorphisms of framed manifolds in the frames.
-/
import Canon.Lemmas.Manifold.FrameComparison.Volume
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PullbackFrame

/-!
# Local diffeomorphisms in frames

## Main results

* `FurtherProofs.PropertyP.exists_frameMatrix`
* `FurtherProofs.PropertyP.forall_det_pos_or_neg`: a local diffeomorphism of a connected manifold
  preserves the orientation or reverses it.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type*}
  [TopologicalSpace W'] [ChartedSpace H' W'] [IsManifold I' ∞ W'] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {e : ι → (w : W) → TangentSpace I w} {e' : ι → (w : W') → TangentSpace I' w}
  {g : W → W'}

/-- **A local diffeomorphism in the frames.** -/
theorem exists_frameMatrix (hg : IsLocalDiffeomorph I I' ∞ g) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I' E' ∞ e' univ) : ∃ B : W → Matrix ι ι ℝ,
      (∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun w => B w i j) ∧ (∀ w, (B w).det ≠ 0) ∧
      ∀ w i, mfderiv I I' g w (e i w) = ∑ j, B w i j • e' j (g w) := by
  have hf := isLocalFrameOn_mpullback hg he'
  refine ⟨frameMatrix hf e, contMDiff_frameMatrix hf he, fun w =>
    (isUnit_det_frameMatrix hf he w).ne_zero, fun w i => ?_⟩
  rw [← sum_frameMatrix_smul hf e i w, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, mfderiv_mpullback hg]

omit [FiniteDimensional ℝ E] [DecidableEq ι] in
/-- A matrix is determined by the combinations of the fields of a frame. -/
theorem matrix_eq_of_sum_smul_eq (he : IsLocalFrameOn I E ∞ e univ) {A B : Matrix ι ι ℝ} {w : W}
    (h : ∀ i, ∑ j, A i j • e j w = ∑ j, B i j • e j w) : A = B := by
  ext i j
  rw [← he.coeff_sum_smul (mem_univ w) (A i) j, h, he.coeff_sum_smul (mem_univ w)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ W] in
/-- A local diffeomorphism of a connected framed manifold preserves the orientation or reverses
it. -/
theorem forall_det_pos_or_neg [PreconnectedSpace W] {B : W → Matrix ι ι ℝ}
    (hB : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun w => B w i j) (h0 : ∀ w, (B w).det ≠ 0) :
    (∀ w, 0 < (B w).det) ∨ ∀ w, (B w).det < 0 := by
  by_contra! h
  obtain ⟨⟨a, ha⟩, b, hb⟩ := h
  have h1 : Continuous fun w => (B w).det :=
    Continuous.matrix_det (continuous_matrix fun i j => (hB i j).continuous)
  obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge h1 ⟨a, ha⟩ ⟨b, hb⟩
  exact h0 c hc

end FurtherProofs.PropertyP
