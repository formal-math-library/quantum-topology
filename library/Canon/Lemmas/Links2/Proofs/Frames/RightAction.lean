import Canon.Bridge.Proofs.Spin.Frames
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.FrameFields
import Canon.Published2.OrientedFrames.Principal

/-!
# The action of matrices on frames

`Canon.PositiveFrames.combine` multiplies a positive frame of an oriented 3-manifold by a matrix of
positive determinant, whose rows give the new vectors.  It is the official right action of
`GL⁺(3, ℝ)` on the oriented frame bundle, for the transposed matrix, whose columns give the new
vectors.  So the matrix `Canon.PositiveFrames.ratio` that carries one frame to another at the same
point is the transpose of the official one.

## Main results

* `Published2.Links.Frames.frames_smul`: the actions agree.
* `Published2.Links.Frames.transposed_ratio`: the matrices between two frames agree.
-/

open scoped Manifold ContDiff
open Manifold Module MulOpposite Matrix

noncomputable section

namespace Published2.Links.Frames

open Published2.OrientedFrames Canon.Skein.FrameParity Canon.SpinBall

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Canon.ManifoldOrientation (𝓡 3) M}

/-- The numbers of the vectors of a frame. -/
abbrev number : Fin (finrank ℝ E3) ≃ Fin 3 := finCongr finrank_euclideanSpace_fin

/-- The official oriented frames are the positive frames of the proofs. -/
abbrev frames (o : Canon.ManifoldOrientation (𝓡 3) M) :
    OrientedFrameBundle (Orientation.ofOther o) ≃ₜ Canon.PositiveFrames o 3 :=
  OrientedFrameBundle.otherHomeomorph finrank_euclideanSpace_fin

/-- The transpose of a matrix of positive determinant, as an element of `GL⁺(3, ℝ)`. -/
def transposed : PosMatrix ≃ GLPos (Fin (finrank ℝ E3)) ℝ where
  toFun A :=
    have h : 0 < (A.1.transpose.submatrix number number).det := by
      rw [det_submatrix_equiv_self, det_transpose]
      exact A.2
    ⟨GeneralLinearGroup.mkOfDetNeZero (A.1.transpose.submatrix number number) h.ne', h⟩
  invFun A := ⟨A.1.1.transpose.submatrix number.symm number.symm, by
    rw [det_submatrix_equiv_self, det_transpose]
    exact A.2⟩
  left_inv A := Subtype.ext (by ext i j; rfl)
  right_inv A := Subtype.ext (Units.ext (by ext i j; rfl))

/-- Both frames lie over the same point of the manifold. -/
theorem foot_frames (p : OrientedFrameBundle (Orientation.ofOther o)) :
    Canon.PositiveFrames.foot o 3 (frames o p) = projection _ p := by
  obtain ⟨b, -, hb⟩ := p.2
  exact congrArg Bundle.TotalSpace.proj (hb _)

/-- **The actions on frames agree.**  Under the identification of the official frames with the
positive frames, the right action of the transpose of a matrix `A` of positive determinant is
`Canon.PositiveFrames.combine A`. -/
theorem frames_smul (A : PosMatrix) (p : OrientedFrameBundle (Orientation.ofOther o)) :
    letI := rightAction (Orientation.ofOther o)
    frames o (op (transposed A) • p) = Canon.PositiveFrames.combine A (frames o p) := by
  refine Subtype.ext (funext fun i => Bundle.TotalSpace.ext ?_ (heq_of_eq ?_))
  · exact (foot_frames p).symm.trans (Canon.PositiveFrames.proj_eq (frames o p) i).symm
  · change ∑ k, A.1 (number (number.symm i)) (number k) • (p.vec k : E3) =
      ∑ j, A.1 i j • (p.vec (number.symm j) : E3)
    rw [Equiv.apply_symm_apply]
    exact number.sum_comp fun j => A.1 i j • (p.vec (number.symm j) : E3)

/-- **The matrices between two frames agree.**  For two frames at the same point, the transpose of
the matrix `Canon.PositiveFrames.ratio` is the official matrix that carries the first frame to the
second. -/
theorem transposed_ratio (p q : OrientedFrameBundle (Orientation.ofOther o))
    (h : projection _ p = projection _ q) :
    transposed (Canon.PositiveFrames.ratio (frames o p) (frames o q)
      ((foot_frames p).trans (h.trans (foot_frames q).symm))) = translation p q h := by
  let := rightAction (Orientation.ofOther o)
  refine (existsUnique_smul_eq p q h).unique ?_ (smul_translation p q h)
  refine (frames o).injective ((frames_smul _ p).trans ?_)
  exact Canon.PositiveFrames.combine_ratio _ _ _

end Published2.Links.Frames
