import Canon.Lemmas.Links2.Proofs.Bordism.Ball
import Canon.Lemmas.Links2.Proofs.Spin.ManifoldSpinStructure
import Canon.Published2.ClosedBall.Spin

/-!
# The spin structure of the four-ball

The proofs take the spin structure of the closed unit ball of `ℝ⁴` from its inclusion in the
quaternions, and the official spin structure comes from the inclusion in `ℝ⁴`.  This file proves
that they agree.

## Main result

* `Published2.Links.SpinBall.pullback_spinStructure`
-/

open Canon.SpinBall (Ball ballBordism ballSpinStructure)
open Manifold Module
open scoped Manifold ContDiff

namespace Published2.Links.SpinBall

/-- The identity from the four-ball of the proofs, as a bordism, to the official one preserves the
orientation. -/
theorem preserves_fourBallDiffeomorph :
    (Manifold.Orientation.ofOther ballBordism.orientation).Preserves (ClosedBall.orientation 4)
      Bordism.fourBallDiffeomorph :=
  (congrArg Manifold.Orientation.ofOther Bordism.fourBall_orientation).symm ▸
    Bordism.preserves_fourBallDiffeomorph

/-- The four-ball of the proofs has at most one spin structure. -/
theorem subsingleton_spinStructure (p₀ : OrientedFrameBundle (ClosedBall.orientation 4)) :
    Subsingleton (Canon.ManifoldSpinStructure ballBordism.orientation 4) := by
  have : ContractibleSpace (ClosedBall 4) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace ballBordism.carrier :=
    Bordism.fourBallDiffeomorph.toHomeomorph.contractibleSpace
  have h : finrank ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) = 4 := by simp
  let q := OrientedFrames.differential preserves_fourBallDiffeomorph.diffeomorph_symm
    (Bordism.fourBallDiffeomorph.symm.contMDiff.of_le (by simp)) (by simp) p₀
  have : Subsingleton (Abelianization (FundamentalGroup ballBordism.carrier
      (OrientedFrameBundle.proj q))) :=
    QuotientGroup.mk_surjective.subsingleton
  have := SpinStructureB.subsingleton_of_subsingleton_abelianization (p₀ := q)
  exact (ManifoldSpin.spinEquiv q h).symm.injective.subsingleton

/-- **The spin structure of the four-ball.**  The spin structure which the proofs give to the closed
unit ball of `ℝ⁴` is the pull-back of the official one by the identity. -/
theorem pullback_spinStructure (p₀ : OrientedFrameBundle (ClosedBall.orientation 4)) :
    (ManifoldSpin.spinEquiv p₀ finrank_euclideanSpace_fin (ClosedBall.spinStructure p₀)).pullback
      (by simp) ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 preserves_fourBallDiffeomorph)
      (Bordism.fourBallDiffeomorph.contMDiff.of_le (by simp)) = ballSpinStructure :=
  (subsingleton_spinStructure p₀).elim _ _

end Published2.Links.SpinBall
