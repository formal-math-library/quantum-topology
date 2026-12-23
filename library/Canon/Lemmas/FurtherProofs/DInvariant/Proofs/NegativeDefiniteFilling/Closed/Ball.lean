import Canon.Bordism.Category
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.SphereProductSum
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.StableInvariance.Ball

/-!
# A ball avoiding finitely many points

An interior point of a bordism is in a positive ball, and after a rescaling the unit sphere of the
ball misses a given finite set.

## Main results

* `FurtherProofs.DInvariant.BordismB.exists_isBall_sphere_avoid`: the ball.
-/

open Set Function Metric Module

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.BordismB

open _root_.BordismB

open FurtherProofs.DInvariant

variable {M N : ClosedOrientedManifold 3}

/-- Four-dimensional Euclidean space. -/
@[reducible] private def R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A ball composed with a linear automorphism of positive determinant is a ball. -/
theorem IsBall.comp_linear {W : BordismB M N} {i : R4 → W.carrier} (hi : W.IsBall i)
    (A : R4 ≃L[ℝ] R4) (hA : 0 < LinearMap.det (A.toLinearEquiv : R4 →ₗ[ℝ] R4)) :
    W.IsBall (i ∘ A) :=
  ⟨fun v => IsLocalDiffeomorphAt.comp _ _ (A.toDiffeomorph.isLocalDiffeomorph v) (hi.1 _),
    hi.2.1.comp A.injective,
    Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun v =>
      Manifold.Orientation.PreservesAt.comp
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hi.2.2 _)
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1
          ((Manifold.Orientation.euclidean_preserves_continuousLinearEquiv_iff A).2 hA) v)
        ((hi.1 _).contMDiffAt.mdifferentiableAt (by simp))
        ((A.toDiffeomorph.contMDiff v).mdifferentiableAt (by simp))⟩

/-- **A positive ball whose unit sphere avoids a finite set.** -/
theorem exists_isBall_sphere_avoid (W : BordismB M N) {x : W.carrier}
    (hx : (𝓡∂ 4).IsInteriorPoint x) (P : Finset W.carrier) :
    ∃ i : R4 → W.carrier, W.IsBall i ∧ ∀ v ∈ Metric.sphere (0 : R4) 1, i v ∉ P := by
  classical
  obtain ⟨f, hf, hfi⟩ := Manifold.exists_interiorBallChart (E := R4) hx
  obtain ⟨c, hc⟩ := Manifold.Orientation.exists_ofModel_preserves (by simp) hf W.orientation
  obtain ⟨i, hi⟩ : ∃ i : R4 → W.carrier, W.IsBall i := by
    rcases _root_.Orientation.eq_or_eq_neg c
      (_root_.Orientation.reindex ℝ R4
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation) (Fintype.card_fin _) with rfl | rfl
    · exact ⟨f, hf, hfi, hc⟩
    · let r : R4 ≃L[ℝ] R4 :=
        (ℝ ∙ (EuclideanSpace.single 0 1 : R4))ᗮ.reflection.toContinuousLinearEquiv
      have hne : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : R4) ≠ 0 := by simp
      have hr : (Manifold.Orientation.euclidean 4).Reverses (Manifold.Orientation.euclidean 4)
          r := by
        refine (Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff r).2 ?_
        have h := Manifold.Orientation.map_smul_reflection_eq_neg hne one_ne_zero one_pos
          (finBasis ℝ R4).orientation
        rw [_root_.Orientation.map_eq_neg_iff_det_neg _ _ (by simp)] at h
        refine lt_of_eq_of_lt (congrArg LinearMap.det ?_) h
        ext v : 1
        simp [r]
      refine ⟨f ∘ r, fun v => IsLocalDiffeomorphAt.comp _ _
        (r.toDiffeomorph.isLocalDiffeomorph v) (hf _), hfi.comp r.injective, ?_⟩
      rw [← Manifold.Orientation.neg_ofModel] at hc
      exact Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun v =>
        Manifold.Orientation.PreservesAt.comp
          (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hc _) (hr v)
          ((hf _).contMDiffAt.mdifferentiableAt (by simp))
          ((r.toDiffeomorph.contMDiff v).mdifferentiableAt (by simp))
  let B : Set ℝ := (P.preimage i hi.2.1.injOn).image norm
  obtain ⟨t, ht, htB⟩ := ((Ioi_infinite (0 : ℝ)).sdiff
    (show B.Finite from Finset.finite_toSet _)).nonempty
  let A : R4 ≃L[ℝ] R4 := ContinuousLinearEquiv.smulLeft (Units.mk0 t (ne_of_gt ht))
  refine ⟨i ∘ A, hi.comp_linear A ?_, fun v hv h => htB ?_⟩
  · have hA : (A.toLinearEquiv : R4 →ₗ[ℝ] R4) = t • LinearMap.id := by
      ext v : 1
      simp [A]
    rw [hA, LinearMap.det_smul, LinearMap.det_id]
    have : (0 : ℝ) < t := ht
    positivity
  · simp only [B, Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_preimage]
    refine ⟨A v, h, ?_⟩
    have : (0 : ℝ) < t := ht
    simp [A, norm_smul, mem_sphere_zero_iff_norm.1 hv, abs_of_pos this]

end FurtherProofs.DInvariant.BordismB

end
