/-
Round caps of the 3-sphere around the pole and images of regions of space in the complement of
the image of a set.
-/
import Canon.Lemmas.Braid.BookRegions
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.SingularHomology.CyclicCovering

/-!
# Contractible regions of the 3-sphere in the complement of the image of a set of space

Space sits in the 3-sphere as the complement of the pole, through the inverse stereographic
projection `Knot.stereoInv`. The last coordinate of the image of a point `x` is
`(‖x‖² - 1) / (‖x‖² + 1)`, an increasing function of `‖x‖`, so the images of the balls around the
origin are the parts of the sphere below a level of the last coordinate, and the complement of
the image of a closed ball is a round cap around the pole. The antipodal map carries that cap
onto the image of an open ball, which shows that the cap is contractible.

## Main statements

* `Knot.mem_image_stereoInv_closedBall`, `Knot.mem_image_stereoInv_ball`: the images of the
  balls around the origin in terms of the last coordinate.
* `Knot.contractibleSpace_compl_image_closedBall`: the complement in the 3-sphere of the image
  of a closed ball is contractible.
* `Knot.isSimpleOpen_sphereLift`: the image of an open contractible set of space disjoint from
  `C` is open and contractible in the complement of the image of `C`.
* `Knot.isSimpleOpen_sphereCap`: the cap around the pole is open and contractible in the
  complement of the image of a set inside the closed ball.
-/

open Set Metric

namespace Knot

/-- The last coordinate of the image of a point `x` of space in the 3-sphere is
`(‖x‖² - 1) / (‖x‖² + 1)`. -/
theorem stereoInv_apply_three (x : EuclideanSpace ℝ (Fin 3)) :
    (stereoInv x : EuclideanSpace ℝ (Fin 4)) 3 = (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) := by
  rw [stereoInv_apply]
  rfl

/-- A point of the 3-sphere is the image of a point of the closed ball of radius `R` of space
exactly when its last coordinate is at most `(R² - 1) / (R² + 1)`. -/
theorem mem_image_stereoInv_closedBall {R : ℝ} (hR : 0 ≤ R)
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    y ∈ stereoInv '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ↔
      (y : EuclideanSpace ℝ (Fin 4)) 3 ≤ (R ^ 2 - 1) / (R ^ 2 + 1) := by
  have hRpos : (0 : ℝ) < R ^ 2 + 1 := by positivity
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxpos : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
    rw [mem_closedBall_zero_iff] at hx
    rw [stereoInv_apply_three, div_le_div_iff₀ hxpos hRpos]
    nlinarith [norm_nonneg x]
  · intro h
    have h3 : (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1 := by
      intro h1
      rw [h1, le_div_iff₀ hRpos] at h
      linarith
    have hy : stereoInv (stereoProj (y : EuclideanSpace ℝ (Fin 4))) = y :=
      Subtype.ext (stereoInv_stereoProj (by simp) h3)
    refine ⟨stereoProj (y : EuclideanSpace ℝ (Fin 4)), ?_, hy⟩
    rw [← hy, stereoInv_apply_three] at h
    set x := stereoProj (y : EuclideanSpace ℝ (Fin 4))
    have hxpos : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
    rw [div_le_div_iff₀ hxpos hRpos] at h
    rw [mem_closedBall_zero_iff]
    exact (sq_le_sq₀ (norm_nonneg x) hR).1 (by nlinarith)

/-- A point of the 3-sphere is the image of a point of the open ball of radius `r` of space
exactly when its last coordinate is less than `(r² - 1) / (r² + 1)`. -/
theorem mem_image_stereoInv_ball {r : ℝ} (hr : 0 < r)
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    y ∈ stereoInv '' ball (0 : EuclideanSpace ℝ (Fin 3)) r ↔
      (y : EuclideanSpace ℝ (Fin 4)) 3 < (r ^ 2 - 1) / (r ^ 2 + 1) := by
  have hrpos : (0 : ℝ) < r ^ 2 + 1 := by positivity
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxpos : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
    rw [mem_ball_zero_iff] at hx
    rw [stereoInv_apply_three, div_lt_div_iff₀ hxpos hrpos]
    nlinarith [norm_nonneg x]
  · intro h
    have h3 : (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1 := by
      intro h1
      rw [h1, lt_div_iff₀ hrpos] at h
      linarith
    have hy : stereoInv (stereoProj (y : EuclideanSpace ℝ (Fin 4))) = y :=
      Subtype.ext (stereoInv_stereoProj (by simp) h3)
    refine ⟨stereoProj (y : EuclideanSpace ℝ (Fin 4)), ?_, hy⟩
    rw [← hy, stereoInv_apply_three] at h
    set x := stereoProj (y : EuclideanSpace ℝ (Fin 4))
    have hxpos : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
    rw [div_lt_div_iff₀ hxpos hrpos] at h
    rw [mem_ball_zero_iff]
    exact (sq_lt_sq₀ (norm_nonneg x) hr.le).1 (by nlinarith)

/-- The antipodal map of the 3-sphere carries the complement of the image of the closed ball of
radius `R` of space onto the image of the open ball of radius `1 / R`. -/
theorem mem_compl_image_closedBall_iff_neg_mem {R : ℝ} (hR : 0 < R)
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    y ∈ (stereoInv '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ ↔
      -y ∈ stereoInv '' ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / R) := by
  have hRpos : (0 : ℝ) < R ^ 2 + 1 := by positivity
  rw [mem_compl_iff, mem_image_stereoInv_closedBall hR.le, mem_image_stereoInv_ball (by positivity),
    not_le]
  have h1 : (((1 / R) ^ 2 - 1) / ((1 / R) ^ 2 + 1) : ℝ) = -((R ^ 2 - 1) / (R ^ 2 + 1)) := by
    field_simp
    ring
  have h2 : ((-y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 3 =
      -(y : EuclideanSpace ℝ (Fin 4)) 3 := rfl
  rw [h1, h2, neg_lt_neg_iff]

/-- The complement in the 3-sphere of the image of a closed ball of space is contractible: it
is a round open cap around the pole. -/
theorem contractibleSpace_compl_image_closedBall {R : ℝ} (hR : 0 < R) :
    ContractibleSpace ↥((stereoInv '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ :
      Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  have hb : ContractibleSpace ↥(ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / R)) :=
    (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self (by positivity)⟩
  have e1 : ↥(ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / R)) ≃ₜ
      ↥(stereoInv '' ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / R)) :=
    isOpenEmbedding_stereoInv.isEmbedding.homeomorphImage _
  have e2 : ↥((stereoInv '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ :
      Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ≃ₜ
      ↥(stereoInv '' ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / R)) :=
    (Homeomorph.neg (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).subtype
      (mem_compl_image_closedBall_iff_neg_mem hR)
  exact (e2.trans e1.symm).contractibleSpace

/-- The image in the 3-sphere of an open contractible subset of space that does not meet `C` is
open and contractible in the complement of the image of `C`. -/
theorem isSimpleOpen_sphereLift {C P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsOpen P) (hPC : Disjoint P C) (hc : ContractibleSpace ↥P) :
    CyclicCovering.IsSimpleOpen (sphereLift C P) := by
  refine ⟨(isOpenMap_stereoInv P hP).preimage continuous_subtype_val, ?_⟩
  have hsub : stereoInv '' P ⊆ range (Subtype.val : ↥((stereoInv '' C)ᶜ) → _) := by
    rw [Subtype.range_coe]
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', h⟩
    rw [stereoInv_injective h] at hx'
    exact Set.disjoint_left.1 hPC hx hx'
  exact ((Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange hsub).trans
    (isOpenEmbedding_stereoInv.isEmbedding.homeomorphImage P).symm).contractibleSpace

/-- The cap around the pole is open and contractible in the complement of the image of a set
inside the closed ball. -/
theorem isSimpleOpen_sphereCap {C : Set (EuclideanSpace ℝ (Fin 3))} {R : ℝ}
    (hR : 0 < R) (hC : C ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) :
    CyclicCovering.IsSimpleOpen (sphereCap C R) := by
  have hcl : IsClosed (stereoInv '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) :=
    ((isCompact_closedBall _ _).image continuous_stereoInv).isClosed
  refine ⟨hcl.isOpen_compl.preimage continuous_subtype_val, ?_⟩
  have := contractibleSpace_compl_image_closedBall hR
  have hsub : (stereoInv '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ ⊆
      range (Subtype.val : ↥((stereoInv '' C)ᶜ) → _) := by
    rw [Subtype.range_coe]
    exact compl_subset_compl.2 (image_mono hC)
  exact (Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange hsub).contractibleSpace

end Knot
