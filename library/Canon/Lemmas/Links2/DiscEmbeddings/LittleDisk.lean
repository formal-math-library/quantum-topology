/-
Little disks as embeddings of a Euclidean space in itself.
-/
import Canon.AlgebraicTopology.Operad.LittleDisks.Disk
import Canon.Lemmas.Links2.DiscEmbeddings.UnitBall

/-!
# Little disks as embeddings of a Euclidean space in itself

A little disk `z ↦ r z + b` maps the open unit ball into itself.  Seen through the contraction of
the Euclidean space onto the ball it is an embedding of the space in itself.

## Main results

* `Published2.DiscEmbeddings.contDiff_littleDisk`, `Published2.DiscEmbeddings.injective_littleDisk`,
  `Published2.DiscEmbeddings.det_fderiv_littleDisk_pos`: the embedding is smooth, injective and
  preserves the orientation.
-/

open Metric OpenPartialHomeomorph Operad Set
open scoped ContDiff

namespace Published2.DiscEmbeddings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : LittleDisk E)

/-- A little disk maps the open unit ball to the open ball of its radius about its centre. -/
theorem radius_smul_add_centre_mem {z : E} (hz : z ∈ ball 0 1) :
    d.radius • z + d.centre ∈ ball d.centre d.radius := by
  rw [mem_ball_iff_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg d.radius_pos.le]
  exact mul_lt_of_lt_one_right d.radius_pos (mem_ball_zero_iff.1 hz)

/-- The image of a little disk lies in the unit ball. -/
theorem ball_centre_subset : ball d.centre d.radius ⊆ ball (0 : E) 1 :=
  ball_subset_ball' (by rw [dist_zero_right]; exact d.radius_add_norm_le)

theorem littleDisk_mem_ball (p : E) :
    d.radius • univUnitBall p + d.centre ∈ ball (0 : E) 1 :=
  ball_centre_subset d (radius_smul_add_centre_mem d (univUnitBall_mem_ball p))

theorem contDiff_littleDisk :
    ContDiff ℝ ∞ fun p : E => univUnitBall.symm (d.radius • univUnitBall p + d.centre) :=
  contDiff_iff_contDiffAt.2 fun p => (contDiffAt_univUnitBall_symm (littleDisk_mem_ball d p)).comp p
    ((contDiff_univUnitBall.const_smul d.radius).add contDiff_const).contDiffAt

theorem injective_littleDisk :
    Function.Injective fun p : E => univUnitBall.symm (d.radius • univUnitBall p + d.centre) := by
  intro p q h
  have h1 := univUnitBall.symm.injOn (littleDisk_mem_ball d p) (littleDisk_mem_ball d q) h
  exact univUnitBall.injOn (mem_univ p) (mem_univ q)
    (smul_right_injective E d.radius_pos.ne' (add_left_injective _ h1))

theorem det_fderiv_littleDisk_pos [FiniteDimensional ℝ E] (p : E) : 0 < LinearMap.det
    (fderiv ℝ (fun p : E => univUnitBall.symm (d.radius • univUnitBall p + d.centre)) p :
      E →ₗ[ℝ] E) := by
  have h1 := ((contDiff_univUnitBall (E := E) (n := 1)).differentiable one_ne_zero p).hasFDerivAt
  have h2 : HasFDerivAt
      (fun p : E => univUnitBall.symm (d.radius • univUnitBall p + d.centre)) _ p :=
    ((contDiffAt_univUnitBall_symm (littleDisk_mem_ball d p)).differentiableAt
      (by simp)).hasFDerivAt.comp p ((h1.const_smul d.radius).add_const d.centre)
  rw [h2.fderiv]
  change 0 < LinearMap.det ((fderiv ℝ (univUnitBall.symm : E → E) _ : E →ₗ[ℝ] E) ∘ₗ
    (d.radius • (fderiv ℝ (univUnitBall : E → E) p : E →ₗ[ℝ] E)))
  rw [LinearMap.det_comp, LinearMap.det_smul]
  exact mul_pos (det_fderiv_univUnitBall_symm_pos (littleDisk_mem_ball d p))
    (mul_pos (pow_pos d.radius_pos _) (det_fderiv_univUnitBall_pos p))

end Published2.DiscEmbeddings
