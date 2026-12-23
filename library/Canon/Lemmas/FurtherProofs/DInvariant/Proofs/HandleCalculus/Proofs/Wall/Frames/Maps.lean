import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Manifold.Orientation.Euclidean
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# Frames along local diffeomorphisms

A continuously differentiable map of an open set which preserves orientation at its points
carries positive frames to positive frames and turns to turns, so classes that are odd on turns
pull back along it.  Four-space is spin.
-/

open Set Function Module

open scoped Manifold Topology ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.HandleCalculus.Wall

section Euclidean

/-- The reflection in a coordinate hyperplane reverses the orientation of four-space. -/
theorem preservesAt_neg_reflection_four (x : EuclideanSpace ℝ (Fin 4)) :
    (-Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4)
      (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)))ᗮ.reflection x := by
  let v₁ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  let r : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (ℝ ∙ v₁)ᗮ.reflection
  refine ⟨r.toLinearEquiv, fun u => ?_, ?_⟩
  · have hd : HasFDerivAt (r : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
        (r.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
        x :=
      r.toContinuousLinearEquiv.hasFDerivAt
    exact (DFunLike.congr_fun hd.hasMFDerivAt.mfderiv u).symm
  · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
    rw [Manifold.Orientation.neg_toFun]
    refine (_root_.Orientation.map_neg _ _).trans ?_
    refine neg_eq_iff_eq_neg.2 ((congrArg
      (fun F : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) =>
        _root_.Orientation.map _ F ((Manifold.Orientation.euclidean 4).toFun x)) ?_).trans
      (Manifold.Orientation.map_smul_reflection_eq_neg (x := v₁) (by simp [v₁]) one_ne_zero
        one_pos _))
    ext v : 1
    simp [r]

end Euclidean

end FurtherProofs.DInvariant.HandleCalculus.Wall
