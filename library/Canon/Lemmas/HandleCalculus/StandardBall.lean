/-
The standard ball as a bordism.
-/
import Canon.Bordism.BallsRemoved
import Canon.Lemmas.Bordism.GluckCriterion.Models
import Canon.Lemmas.Bordism.GluckCriterion.TubeCut
import Canon.Lemmas.Bordism.SphereProductSum

/-!
# The standard ball as a bordism

The closed sphere of dimension `m + 1` is cut along a ball of a positive chart, which gives the
standard ball.

## Main results

* `HandleCalculus.exists_positiveChart`: a chart that preserves orientation about a point of an
  oriented manifold.
* `HandleCalculus.exists_standardBall`: for `1 ≤ m` there is a bordism identified with the
  standard ball of `ℝ^(m + 1)`.
-/

open Set Function Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

open BordismB

variable {m : ℕ}

/-- A closed bordism with a point has a positive chart of all of `ℝ^(m + 1)`. -/
theorem exists_positiveChart
    (X : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m))
    (x : X.carrier) :
    ∃ F : EuclideanSpace ℝ (Fin (m + 1)) → X.carrier,
      IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ F ∧ Injective F ∧
        (Manifold.Orientation.euclidean (m + 1)).Preserves X.orientation F := by
  have hx : (𝓡∂ (m + 1)).IsInteriorPoint x := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro h
    have h' : x ∈ (𝓡∂ (m + 1)).boundary X.carrier := h
    rw [X.boundary_eq] at h'
    rcases h' with ⟨⟨-, p⟩, -⟩ | ⟨⟨-, p⟩, -⟩ <;> exact isEmptyElim p
  obtain ⟨i, hi, hii⟩ := Manifold.exists_interiorBallChart hx
  obtain ⟨c, hc⟩ := Manifold.Orientation.exists_ofModel_preserves (by simp) hi X.orientation
  rcases _root_.Orientation.eq_or_eq_neg c
    (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin (m + 1)))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 1)).symm)
      (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.orientation)
    (Fintype.card_fin _) with rfl | rfl
  · exact ⟨i, hi, hii, hc⟩
  · let r : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (m + 1))))ᗮ.reflection
    have hr : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ r :=
      r.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
    have hne : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (m + 1))) ≠ 0 := by simp
    refine ⟨i ∘ r, fun v => IsLocalDiffeomorphAt.comp _ _ (hr v) (hi _), hii.comp r.injective,
      fun v => Manifold.Orientation.PreservesAt.comp (hc (r v)) ?_
        ((hi _).contMDiffAt.mdifferentiableAt (by simp))
        ((hr v).contMDiffAt.mdifferentiableAt (by simp))⟩
    rw [← Manifold.Orientation.neg_ofModel]
    refine Manifold.Orientation.preservesAt_ofModel_neg_of_det_neg _ ?_
    rw [show fderiv ℝ (r : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) v =
        r.toLinearEquiv.toLinearMap.toContinuousLinearMap from
      r.toLinearEquiv.toLinearMap.toContinuousLinearMap.fderiv]
    show LinearMap.det r.toLinearEquiv.toLinearMap < 0
    refine (Submodule.det_reflection _).trans_lt ?_
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hne]
    norm_num

/-- The standard ball exists. -/
theorem exists_standardBall (hm : 1 ≤ m) :
    ∃ (W : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m))
      (ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))), IsStandardBall W ι := by
  obtain ⟨F, hF, hFi, hFo⟩ := exists_positiveChart (BordismB.sphere m) (Classical.arbitrary _)
  have hX : IsDomain (BordismB.sphere m).orientation (BordismB.sphere m) id :=
    ⟨injective_id, contMDiff_id, fun {_ _ _ _ _} _ {_ _ _} _ _ hf => hf,
      Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun x =>
        (BordismB.sphere m).orientation.preservesAt_id x⟩
  obtain ⟨W, -, κ, -, -, hW, -, hr, -, hout, -, -, -⟩ :=
    hX.exists_cut_tube (isRadialCollar_radial hm) hF hFi hFo
      (fun a _ _ => by simp) (fun x => isEmptyElim x) (fun x => isEmptyElim x)
  refine ⟨W, κ, hW, ?_, fun z => (hout z).trans ?_⟩
  · rw [hr]
    ext v
    simp
  · simp [Manifold.radial]

end HandleCalculus

end
