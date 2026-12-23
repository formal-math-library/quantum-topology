/-
Smooth parametrisations of pieces of the three-sphere of unit quaternions.
-/
import Canon.InstantonFloer.ArcLink
import Canon.Lemmas.InstantonFloer.CylinderData
import Canon.Lemmas.InstantonFloer.SphereIntegral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Pieces of the three-sphere

Each chart of the three-sphere gives, round each of its points, a smooth parametrisation of a piece
of the sphere by a ball of `ℝ³`, which is defined on the whole space, and a smooth inverse on the
cone over the piece.

## Main definitions

* `FurtherProofs.InstantonKnot.Model.IsPatch`: such a parametrisation.

## Main results

* `FurtherProofs.InstantonKnot.Model.exists_isPatch`: charts give parametrisations.
-/

open scoped ContDiff Manifold Quaternion Topology
open Metric Set SingularInstanton

noncomputable section

namespace FurtherProofs.InstantonKnot.Model

/-- The function `P` parametrises a piece of the sphere of unit quaternions by a ball of `ℝ³`, and
`Φ` is its inverse on the part `O` of the cone over that piece. -/
structure IsPatch (P : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]) (Φ : ℍ[ℝ] → EuclideanSpace ℝ (Fin 3))
    (O : Set ℍ[ℝ]) (r : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ P
  norm_eq_one (v : EuclideanSpace ℝ (Fin 3)) : ‖P v‖ = 1
  isOpen : IsOpen O
  contDiffOn : ContDiffOn ℝ ∞ Φ O
  mem_ball {y : ℍ[ℝ]} : y ∈ O → Φ y ∈ ball 0 r
  apply_apply {y : ℍ[ℝ]} : y ∈ O → P (Φ y) = ‖y‖⁻¹ • y
  mem {v : EuclideanSpace ℝ (Fin 3)} : v ∈ ball 0 r → P v ∈ O
  leftInverse {v : EuclideanSpace ℝ (Fin 3)} : v ∈ ball 0 r → Φ (P v) = v

private theorem fact_finrank : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank

/-- The radial projection of the non-zero quaternions to the three-sphere is smooth. -/
theorem exists_radialProjection : ∃ ρ : ℍ[ℝ] → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    (∀ y ≠ 0, toQuaternion (ρ y) = ‖y‖⁻¹ • y) ∧ ContMDiffOn 𝓘(ℝ, ℍ[ℝ]) (𝓡 3) ∞ ρ {0}ᶜ := by
  let U : TopologicalSpace.Opens ℍ[ℝ] := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hg : ∀ y : U, Quaternion.linearIsometryEquivTuple (‖(y : ℍ[ℝ])‖⁻¹ • (y : ℍ[ℝ])) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun y => mem_sphere_zero_iff_norm.2
    ((LinearIsometryEquiv.norm_map _ _).trans (norm_inv_norm_smul y.2))
  have h1 : ContMDiff 𝓘(ℝ, ℍ[ℝ]) (𝓡 3) ∞ (codRestrict _ _ hg) :=
    (Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.contDiff.contMDiff.comp
      fun y : U => contMDiffAt_subtype_iff.2 (contDiffAt_inv_norm_smul y.2).contMDiffAt
        ).codRestrict_sphere hg
  classical
  let ρ : ℍ[ℝ] → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun y =>
    if h : y ≠ 0 then codRestrict _ _ hg ⟨y, h⟩ else codRestrict _ _ hg ⟨1, one_ne_zero⟩
  have hρ : ∀ y : U, ρ y = codRestrict _ _ hg y := fun y => dif_pos y.2
  refine ⟨ρ, fun y hy => ?_, fun y hy => ?_⟩
  · rw [hρ ⟨y, hy⟩, val_codRestrict_apply, toQuaternion_eq_symm,
      LinearIsometryEquiv.symm_apply_apply]
  · exact (contMDiffAt_subtype_iff (x := (⟨y, hy⟩ : U)).1
      ((h1 ⟨y, hy⟩).congr_of_eventuallyEq (.of_forall hρ))).contMDiffWithinAt

/-- A chart of the sphere gives, round each of its points, such a piece; it lies over a given
neighbourhood of the point. -/
theorem exists_isPatch {φ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (EuclideanSpace ℝ (Fin 3))} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ _)
    {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hq : q ∈ φ.source)
    {W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hW : W ∈ 𝓝 q) :
    ∃ P Φ O, ∃ r > 0, IsPatch P Φ O r ∧ ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r,
      ∃ y ∈ φ.source ∩ W, P v = toQuaternion y ∧ φ y = φ q + v := by
  obtain ⟨ρ, hρ, hρs⟩ := exists_radialProjection
  have hsymm := contMDiffOn_symm_of_mem_maximalAtlas hφ
  obtain ⟨R, hR, hRW⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (φ.open_target.mem_nhds (φ.map_source hq))
    ((φ.continuousAt_symm (φ.map_source hq)).preimage_mem_nhds (by rwa [φ.left_inv hq])))
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  let κ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v => φ q + χ v • v
  have hκ : ∀ v, κ v ∈ ball (φ q) R := fun v => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg χ.nonneg]
    by_cases hv : v ∈ ball 0 R
    · exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans_lt (mem_ball_zero_iff.1 hv)
    · rw [χ.zero_of_le_dist (not_lt.1 hv), zero_mul]
      exact hR
  have hκ' : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (R / 2), κ v = φ q + v := fun v hv => by
    simp only [κ, χ.one_of_mem_closedBall (ball_subset_closedBall hv), one_smul]
  have hκs : ContDiff ℝ ∞ κ := contDiff_const.add (χ.contDiff.smul contDiff_id)
  let O := {0}ᶜ ∩ ρ ⁻¹' (φ.source ∩ φ ⁻¹' ball (φ q) (R / 2))
  have hsub : ball (φ q) (R / 2) ⊆ ball (φ q) R := ball_subset_ball (half_le_self hR.le)
  have hval : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (R / 2), φ q + v ∈ ball (φ q) (R / 2) :=
    fun v hv => by rwa [mem_ball_iff_norm, add_sub_cancel_left, ← mem_ball_zero_iff]
  have hinj : ∀ {y : ℍ[ℝ]} {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}, y = toQuaternion x →
      y ≠ 0 ∧ ρ y = x := by
    rintro _ x rfl
    have h1 : ‖toQuaternion x‖ = 1 := by simp [norm_toQuaternion]
    have h0 : toQuaternion x ≠ 0 := norm_ne_zero_iff.1 (by simp [h1])
    refine ⟨h0, Subtype.ext ?_⟩
    have h2 := hρ _ h0
    rw [h1, inv_one, one_smul, toQuaternion_eq_symm, toQuaternion_eq_symm] at h2
    exact (LinearIsometryEquiv.injective _) h2
  refine ⟨fun v => toQuaternion (φ.symm (κ v)), fun y => φ (ρ y) - φ q, O, R / 2, half_pos hR,
    ⟨?_, fun v => by simp [norm_toQuaternion], ?_, ?_, ?_, ?_, ?_, ?_⟩, fun v hv => ?_⟩
  · refine contDiff_toQuaternion.comp (contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp
      (contMDiffOn_univ.1 ((hsymm.comp hκs.contMDiff.contMDiffOn fun v _ => (hRW (hκ v)).1)))))
  · exact hρs.continuousOn.isOpen_inter_preimage isOpen_compl_singleton
      (φ.isOpen_inter_preimage isOpen_ball)
  · exact contMDiffOn_iff_contDiffOn.1 (((contMDiffOn_of_mem_maximalAtlas hφ).comp
      (hρs.mono inter_subset_left) fun y hy => hy.2.1).sub contMDiffOn_const)
  · exact fun {y} hy => mem_ball_zero_iff.2 (mem_ball_iff_norm.1 hy.2.2)
  · intro y hy
    rw [hκ' _ (mem_ball_zero_iff.2 (mem_ball_iff_norm.1 hy.2.2)), add_sub_cancel,
      φ.left_inv hy.2.1, hρ y hy.1]
  · intro v hv
    obtain ⟨h0, h1⟩ := hinj (x := φ.symm (κ v)) rfl
    refine ⟨h0, ?_⟩
    rw [mem_preimage, h1, hκ' v hv]
    have h2 := (hRW (hsub (hval v hv))).1
    exact ⟨φ.map_target h2, by rw [mem_preimage, φ.right_inv h2]; exact hval v hv⟩
  · intro v hv
    rw [(hinj (x := φ.symm (κ v)) rfl).2, hκ' v hv, φ.right_inv (hRW (hsub (hval v hv))).1,
      add_sub_cancel_left]
  · have h2 := hRW (hsub (hval v hv))
    exact ⟨φ.symm (φ q + v), ⟨φ.map_target h2.1, h2.2⟩,
      congrArg (fun w => toQuaternion (φ.symm w)) (hκ' v hv), φ.right_inv h2.1⟩

end FurtherProofs.InstantonKnot.Model
