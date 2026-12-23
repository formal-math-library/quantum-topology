/-
Every compact oriented surface of genus zero is a disc with round holes.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.RoundHoles
import Canon.Lemmas.Bordism.EuclideanPlane
import Canon.Lemmas.GoldmanTuraev.Geometry.Interior
import Canon.Lemmas.Skein.DiscHolesType
import Canon.Lemmas.Surface.PointedClassification

/-!
# Surfaces of genus zero as discs with round holes

Let `S` be a compact connected oriented smooth surface of genus zero with `n + 1` boundary circles
and `x` a point of its boundary.  For every disc with `n` round holes
`P : GoldmanTuraev.PlanarSurface n` there is a smooth embedding of `S` in the plane which preserves
orientation, has image `P.carrier` and carries `x` to the base point of `P`.  So working with these
discs is no restriction, and it does not matter which of them is taken.

## Main results

* `GoldmanTuraev.PlanarSurface.exists_embedding_range_eq_carrier`: the statement above.
-/

open Metric Set Surface
open scoped Manifold ContDiff

universe u

noncomputable section

namespace GoldmanTuraev

namespace PlanarSurface

variable {n : ℕ} (P : PlanarSurface n)

/-- The point of the plane with given unit coordinate: the outer circle is the unit circle of the
complex plane in this coordinate. -/
def fromUnit (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  P.centre + P.radius • Complex.orthonormalBasisOneI.repr z

/-- The unit coordinate of the centre of a hole. -/
def unitCentre (i : Fin n) : ℂ :=
  Complex.orthonormalBasisOneI.repr.symm (P.radius⁻¹ • (P.holeCentre i - P.centre))

/-- The unit coordinate carries the centre of a hole to the centre of the hole. -/
theorem fromUnit_unitCentre (i : Fin n) : P.fromUnit (P.unitCentre i) = P.holeCentre i := by
  rw [fromUnit, unitCentre, LinearIsometryEquiv.apply_symm_apply, smul_smul,
    mul_inv_cancel₀ P.radius_pos.ne', one_smul, add_sub_cancel]

/-- The unit coordinate carries the origin to the centre of the outer circle. -/
theorem fromUnit_zero : P.fromUnit 0 = P.centre := by
  rw [fromUnit, map_zero, smul_zero, add_zero]

/-- The unit coordinate multiplies distances by the radius of the outer circle. -/
theorem dist_fromUnit (z w : ℂ) : dist (P.fromUnit z) (P.fromUnit w) = P.radius * ‖z - w‖ := by
  rw [fromUnit, fromUnit, dist_add_left, dist_smul₀, LinearIsometryEquiv.dist_map, dist_eq_norm,
    Real.norm_of_nonneg P.radius_pos.le]

/-- The holes in the unit coordinate. -/
def unitHoles : ComplementaryLemmas.DiscHoles n where
  centre := P.unitCentre
  radius i := P.radius⁻¹ * P.holeRadius i
  radius_pos i := mul_pos (inv_pos.2 P.radius_pos) (P.holeRadius_pos i)
  norm_add_lt i := by
    have h := dist_add_lt_of_closedBall_subset_ball (P.holeRadius_pos i).le (P.subset_ball i)
    rw [← fromUnit_unitCentre, ← P.fromUnit_zero, dist_fromUnit, sub_zero] at h
    have h1 := mul_lt_mul_of_pos_left h (inv_pos.2 P.radius_pos)
    rwa [mul_add, inv_mul_cancel_left₀ P.radius_pos.ne', inv_mul_cancel₀ P.radius_pos.ne'] at h1
  add_lt_norm_sub i j hij := by
    have h := (disjoint_closedBall_closedBall_iff (P.holeRadius_pos i).le
      (P.holeRadius_pos j).le).1 (P.disjoint hij)
    rw [← fromUnit_unitCentre, ← fromUnit_unitCentre, dist_fromUnit] at h
    have h1 := mul_lt_mul_of_pos_left h (inv_pos.2 P.radius_pos)
    rwa [mul_add, inv_mul_cancel_left₀ P.radius_pos.ne'] at h1

/-- The unit coordinate carries the unit disc with holes onto the surface. -/
theorem fromUnit_mem_carrier {z : ℂ} : P.fromUnit z ∈ P.carrier ↔ z ∈ P.unitHoles.region := by
  have h0 : P.fromUnit z ∈ closedBall P.centre P.radius ↔ ‖z‖ ≤ 1 := by
    rw [mem_closedBall, ← P.fromUnit_zero, dist_fromUnit, sub_zero,
      mul_le_iff_le_one_right P.radius_pos]
  have h1 : ∀ i, P.fromUnit z ∈ ball (P.holeCentre i) (P.holeRadius i) ↔
      ¬ P.unitHoles.radius i ≤ ‖z - P.unitHoles.centre i‖ := fun i => by
    rw [mem_ball, ← fromUnit_unitCentre, dist_fromUnit, not_le]
    exact (lt_inv_mul_iff₀ P.radius_pos).symm
  rw [ComplementaryLemmas.DiscHoles.mem_region, carrier, mem_sdiff, h0, mem_iUnion, not_exists]
  exact and_congr_right fun _ => forall_congr' fun i => by rw [h1, not_not]

/-- Every point of the plane has a unit coordinate. -/
theorem fromUnit_surjective (y : EuclideanSpace ℝ (Fin 2)) : ∃ z, P.fromUnit z = y :=
  ⟨Complex.orthonormalBasisOneI.repr.symm (P.radius⁻¹ • (y - P.centre)), by
    rw [fromUnit, LinearIsometryEquiv.apply_symm_apply, smul_smul,
      mul_inv_cancel₀ P.radius_pos.ne', one_smul, add_sub_cancel]⟩

/-- The unit coordinate is smooth. -/
theorem contDiff_fromUnit : ContDiff ℝ ∞ P.fromUnit :=
  contDiff_const.add (Complex.orthonormalBasisOneI.repr.contDiff.const_smul P.radius)

/-- The unit coordinate preserves orientation. -/
theorem preserves_fromUnit :
    PlanarDomain.planeOrientation.Preserves (Manifold.Orientation.euclidean 2) P.fromUnit := by
  intro z
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => P.centre + P.radius • y)
      (P.radius • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (Complex.orthonormalBasisOneI.repr z) :=
    ((hasFDerivAt_id _).const_smul P.radius).const_add P.centre
  refine Manifold.Orientation.PreservesAt.comp
    (f := (Complex.orthonormalBasisOneI.repr : ℂ → EuclideanSpace ℝ (Fin 2)))
    (g := fun y : EuclideanSpace ℝ (Fin 2) => P.centre + P.radius • y)
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
    (BordismB.preserves_complexToEuclidean z) hd.differentiableAt.mdifferentiableAt
    ((Complex.orthonormalBasisOneI.repr.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
  rw [hd.fderiv]
  have h : (P.radius • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).det =
      P.radius ^ 2 := by
    rw [ContinuousLinearMap.det]
    simp [LinearMap.det_smul]
  rw [h]
  exact pow_pos P.radius_pos 2

/-- The unit disc with `n` holes is a surface of genus `0` with `n + 1` boundary circles. -/
theorem isOfType_region : IsOfType P.unitHoles.region 0 (n + 1) 0 := by
  have h : Skein.discWithHoles P.unitHoles.centre P.unitHoles.radius = P.unitHoles.region := by
    ext z
    simp [Skein.discWithHoles, ComplementaryLemmas.DiscHoles.mem_region, dist_eq_norm]
  rw [← h]
  refine Skein.isOfType_discWithHoles ⟨fun i => ⟨P.unitHoles.radius_pos i, ?_⟩, fun i j hij => ?_⟩
  · refine closedBall_subset_ball' ?_
    rw [dist_zero_right, add_comm]
    exact P.unitHoles.norm_add_lt i
  · refine closedBall_disjoint_closedBall ?_
    rw [dist_eq_norm]
    exact P.unitHoles.add_lt_norm_sub i j hij

/-- A disc with `n` round holes is a compact connected orientable surface of genus `0` with `n + 1`
boundary circles. -/
theorem isOfType_carrier : IsOfType P.carrier 0 (n + 1) 0 := by
  have hr : P.radius ≠ 0 := P.radius_pos.ne'
  let F : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Complex.orthonormalBasisOneI.repr.toHomeomorph.trans (Homeomorph.smulOfNeZero _ hr)).trans
      (Homeomorph.addLeft P.centre)
  exact P.isOfType_region.of_homeomorph
    (F.subtype fun z => (P.fromUnit_mem_carrier (z := z)).symm)

/-- **Every compact oriented surface of genus zero is a disc with round holes.**  Let `S` be a
compact connected oriented smooth surface of genus `0` with `n + 1` boundary circles and `x` a point
of its boundary.  For every disc with `n` round holes `P` there is a smooth embedding of `S` in the
plane, with invertible differentials that preserve orientation, which carries `S` onto `P.carrier`
and `x` to the base point of `P`. -/
theorem exists_embedding_range_eq_carrier {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (h : IsOfType S 0 (n + 1) 0) {x : S}
    (hx : x ∈ (𝓡∂ 2).boundary S) :
    ∃ f : S → EuclideanSpace ℝ (Fin 2), Topology.IsClosedEmbedding f ∧
      ContMDiff (𝓡∂ 2) (𝓡 2) ∞ f ∧ o.Preserves (Manifold.Orientation.euclidean 2) f ∧
      range f = P.carrier ∧ f x = P.basePoint := by
  have := h.compactSpace
  obtain ⟨z, hz, hzP⟩ : ∃ z : P.unitHoles.region, ‖(z : ℂ)‖ = 1 ∧ P.fromUnit z = P.basePoint := by
    obtain ⟨z, hz⟩ := P.fromUnit_surjective P.basePoint
    refine ⟨⟨z, P.fromUnit_mem_carrier.1 (hz ▸ P.basePoint.2)⟩, ?_, hz⟩
    have h1 := dist_circlePoint P.centre P.radius P.baseAngle P.radius_pos.le
    rw [show circlePoint P.centre P.radius P.baseAngle = P.basePoint from rfl, ← hz,
      ← P.fromUnit_zero, dist_fromUnit, sub_zero] at h1
    exact (mul_eq_left₀ P.radius_pos.ne').1 h1
  have hzb : z ∈ (𝓡∂ 2).boundary P.unitHoles.region :=
    P.unitHoles.boundary_eq ▸ mem_iUnion.2 ⟨0, hz⟩
  obtain ⟨Φ, hΦ, hΦx⟩ := exists_diffeomorph_of_isOfType_apply_eq o P.unitHoles.orientation h
    P.isOfType_region hx hzb
  have hι : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ fun w : P.unitHoles.region => P.fromUnit w :=
    P.contDiff_fromUnit.contMDiff.comp P.unitHoles.isSmoothDomain_val.contMDiff
  have hf : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ fun s : S => P.fromUnit (Φ s) := hι.comp Φ.contMDiff
  refine ⟨fun s => P.fromUnit (Φ s), hf.continuous.isClosedEmbedding fun s t hst => ?_, hf,
    fun s => ?_, ?_, ?_⟩
  · have h1 : dist (P.fromUnit (Φ s)) (P.fromUnit (Φ t)) = 0 := dist_eq_zero.2 hst
    rw [dist_fromUnit, mul_eq_zero, or_iff_right P.radius_pos.ne', norm_eq_zero, sub_eq_zero] at h1
    exact Φ.injective (Subtype.ext h1)
  · have h1 := (P.preserves_fromUnit (Φ s)).comp (P.unitHoles.preserves_val (Φ s))
      (P.contDiff_fromUnit.contMDiff.mdifferentiableAt (by simp))
      (P.unitHoles.isSmoothDomain_val.contMDiff.mdifferentiableAt (by simp))
    exact h1.comp (hΦ s) (hι.mdifferentiableAt (by simp)) (Φ.contMDiff.mdifferentiableAt (by simp))
  · refine Subset.antisymm (range_subset_iff.2 fun s => P.fromUnit_mem_carrier.2 (Φ s).2)
      fun y hy => ?_
    obtain ⟨w, rfl⟩ := P.fromUnit_surjective y
    refine ⟨Φ.symm ⟨w, P.fromUnit_mem_carrier.1 hy⟩, ?_⟩
    beta_reduce
    rw [Φ.apply_symm_apply]
  · beta_reduce
    rw [hΦx, hzP]

end PlanarSurface

end GoldmanTuraev
