/-
The cylinder over the flat three-torus is glued from two copies of itself.
-/
import Canon.Lemmas.InstantonFloer.TorusArc
import Canon.Lemmas.InstantonFloer.CylinderGluing

/-!
# Gluing two cylinders over the flat three-torus

The cylinder `[0, 1] × T³` is glued from two copies of itself along its two halves; the halves
carry products `[0, 1] × K` into themselves, the vertical arcs onto the two halves of the vertical
arcs, and vertical vectors to vertical vectors.

* `InstantonFloer.TorusAxis.isGluing_cylinder`: the gluing of the oriented cobordisms.
* `InstantonFloer.TorusAxis.preimage_lowerHalf_cylinderOver`,
  `InstantonFloer.TorusAxis.preimage_upperHalf_cylinderOver`: the products `[0, 1] × K`.
* `InstantonFloer.TorusAxis.lowerHalf_arc`, `InstantonFloer.TorusAxis.upperHalf_arc`: the
  vertical arcs.
* `InstantonFloer.TorusAxis.mfderiv_lowerHalf_vertical`,
  `InstantonFloer.TorusAxis.mfderiv_upperHalf_vertical`: the vertical vectors.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Manifold.ProdOverHalfSpace

noncomputable section

namespace InstantonFloer.TorusAxis

open InstantonFloer.OrientedCylinder

/-- The cylinder over the flat three-torus is glued from two copies of itself, the first onto
the lower half and the second onto the upper half. -/
theorem isGluing_cylinder :
    cylinder.IsGluing cylinder cylinder
      (lowerHalf : Space 3 (FlatTorus 3) → Space 3 (FlatTorus 3))
      (upperHalf : Space 3 (FlatTorus 3) → Space 3 (FlatTorus 3)) :=
  orientedCylinder_isGluing closedManifold orientation

/-- The lower half of the cylinder carries the product `[0, 1] × K` into itself, and nothing
else. -/
theorem preimage_lowerHalf_cylinderOver (K : Set (FlatTorus 3)) :
    (lowerHalf : Space 3 (FlatTorus 3) → Space 3 (FlatTorus 3)) ⁻¹' cylinderOver K =
      cylinderOver K := by
  ext p
  change (toProd (lowerHalf p)).2 ∈ K ↔ (toProd p).2 ∈ K
  rw [snd_toProd_lowerHalf]

/-- The upper half of the cylinder carries the product `[0, 1] × K` into itself, and nothing
else. -/
theorem preimage_upperHalf_cylinderOver (K : Set (FlatTorus 3)) :
    (upperHalf : Space 3 (FlatTorus 3) → Space 3 (FlatTorus 3)) ⁻¹' cylinderOver K =
      cylinderOver K := by
  ext p
  change (toProd (upperHalf p)).2 ∈ K ↔ (toProd p).2 ∈ K
  rw [snd_toProd_upperHalf]

/-- The lower half of the cylinder carries the vertical arc through `x`, run at double speed,
onto the first half of the vertical arc through `x`. -/
theorem lowerHalf_arc (x : FlatTorus 3) (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) :
    (lowerHalf (arc x (projIcc (0 : ℝ) 1 zero_le_one (2 * t))) : Space 3 (FlatTorus 3)) =
      arc x t := by
  change (lowerHalf (ofProd (projIcc (0 : ℝ) 1 zero_le_one (2 * t), x)) :
    Space 3 (FlatTorus 3)) = ofProd (t, x)
  refine ext_toProd (m := 3) (Y := FlatTorus 3) ?_ ?_
  · rw [coe_fst_toProd_lowerHalf]
    change ((projIcc (0 : ℝ) 1 zero_le_one (2 * t) : Icc (0 : ℝ) 1) : ℝ) / 2 = t
    rw [projIcc_of_mem zero_le_one ⟨by linarith [t.2.1], by linarith⟩]
    change 2 * (t : ℝ) / 2 = t
    ring
  · rw [snd_toProd_lowerHalf]
    rfl

/-- The upper half of the cylinder carries the vertical arc through `x`, run at double speed,
onto the second half of the vertical arc through `x`. -/
theorem upperHalf_arc (x : FlatTorus 3) (t : unitInterval) (ht : 1 / 2 ≤ (t : ℝ)) :
    (upperHalf (arc x (projIcc (0 : ℝ) 1 zero_le_one (2 * t - 1))) : Space 3 (FlatTorus 3)) =
      arc x t := by
  change (upperHalf (ofProd (projIcc (0 : ℝ) 1 zero_le_one (2 * t - 1), x)) :
    Space 3 (FlatTorus 3)) = ofProd (t, x)
  refine ext_toProd (m := 3) (Y := FlatTorus 3) ?_ ?_
  · rw [coe_fst_toProd_upperHalf]
    change (1 + ((projIcc (0 : ℝ) 1 zero_le_one (2 * t - 1) : Icc (0 : ℝ) 1) : ℝ)) / 2 = t
    rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith [t.2.2]⟩]
    change (1 + (2 * (t : ℝ) - 1)) / 2 = t
    ring
  · rw [snd_toProd_upperHalf]
    rfl

/-- The differential of the lower half of the cylinder keeps the vertical vectors. -/
theorem mfderiv_lowerHalf_vertical (p : Space 3 (FlatTorus 3)) (w : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1))
      (lowerHalf : Space 3 (FlatTorus 3) → Space 3 (FlatTorus 3)) p (modelEquiv 3 (0, w)) =
      modelEquiv 3 (0, w) := by
  have h := mfderiv_affineMap (m := 3) (Y := FlatTorus 3) IntervalOverPoint.lowerHalf_mem p
  have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin (3 + 1)) => L (modelEquiv 3 (0, w))) h
  refine h2.trans ?_
  change modelEquiv 3 ((mfderiv (𝓡∂ 1) (𝓡∂ 1) _ (toProd p).1).prodMap
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
    ((modelEquiv 3).symm (modelEquiv 3 (0, w)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact congrArg (modelEquiv 3) (Prod.ext
    (map_zero (mfderiv (𝓡∂ 1) (𝓡∂ 1) _ (toProd (m := 3) (P := Icc (0 : ℝ) 1 × FlatTorus 3) p).1))
    rfl)

/-- The differential of the upper half of the cylinder keeps the vertical vectors. -/
theorem mfderiv_upperHalf_vertical (p : Space 3 (FlatTorus 3)) (w : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1))
      (upperHalf : Space 3 (FlatTorus 3) → Space 3 (FlatTorus 3)) p (modelEquiv 3 (0, w)) =
      modelEquiv 3 (0, w) := by
  have h := mfderiv_affineMap (m := 3) (Y := FlatTorus 3) IntervalOverPoint.upperHalf_mem p
  have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin (3 + 1)) => L (modelEquiv 3 (0, w))) h
  refine h2.trans ?_
  change modelEquiv 3 ((mfderiv (𝓡∂ 1) (𝓡∂ 1) _ (toProd p).1).prodMap
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
    ((modelEquiv 3).symm (modelEquiv 3 (0, w)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact congrArg (modelEquiv 3) (Prod.ext
    (map_zero (mfderiv (𝓡∂ 1) (𝓡∂ 1) _ (toProd (m := 3) (P := Icc (0 : ℝ) 1 × FlatTorus 3) p).1))
    rfl)

/-- The points of the vertical arc through `x` are the points of the product `[0, 1] × {x}`. -/
theorem range_arc_eq (x : FlatTorus 3) : range (arc x) = cylinderOver {x} := by
  ext p
  exact mem_range_arc

/-- The product `[0, 1] × K` is the union of its images under the two halves of the cylinder. -/
theorem cylinderOver_eq_union_image (K : Set (FlatTorus 3)) :
    cylinderOver K =
      (lowerHalf : Space 3 (FlatTorus 3) → Space 3 (FlatTorus 3)) '' cylinderOver K ∪
        (upperHalf : Space 3 (FlatTorus 3) → Space 3 (FlatTorus 3)) '' cylinderOver K := by
  have hcov : range (lowerHalf : Space 3 (FlatTorus 3) → Space 3 (FlatTorus 3)) ∪
      range (upperHalf : Space 3 (FlatTorus 3) → Space 3 (FlatTorus 3)) = univ :=
    isGluing_cylinder.2.2.2.2.2.2.2.2.1
  ext p
  constructor
  · intro hp
    rcases (hcov ▸ mem_univ p : p ∈ range (lowerHalf : Space 3 (FlatTorus 3) → _) ∪
      range (upperHalf : Space 3 (FlatTorus 3) → _)) with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact Or.inl ⟨q, (preimage_lowerHalf_cylinderOver K) ▸
        (show q ∈ (lowerHalf : Space 3 (FlatTorus 3) → _) ⁻¹' cylinderOver K from hp), rfl⟩
    · exact Or.inr ⟨q, (preimage_upperHalf_cylinderOver K) ▸
        (show q ∈ (upperHalf : Space 3 (FlatTorus 3) → _) ⁻¹' cylinderOver K from hp), rfl⟩
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact ((preimage_lowerHalf_cylinderOver K).symm ▸ hq :
        q ∈ (lowerHalf : Space 3 (FlatTorus 3) → _) ⁻¹' cylinderOver K)
    · exact ((preimage_upperHalf_cylinderOver K).symm ▸ hq :
        q ∈ (upperHalf : Space 3 (FlatTorus 3) → _) ⁻¹' cylinderOver K)

/-- The vertical arc through `x` is the union of its images under the two halves of the
cylinder. -/
theorem range_arc_eq_union_image (x : FlatTorus 3) :
    range (arc x) =
      (lowerHalf : Space 3 (FlatTorus 3) → Space 3 (FlatTorus 3)) '' range (arc x) ∪
        (upperHalf : Space 3 (FlatTorus 3) → Space 3 (FlatTorus 3)) '' range (arc x) := by
  have h := cylinderOver_eq_union_image ({x} : Set (FlatTorus 3))
  rwa [← range_arc_eq] at h

/-- The diffeomorphism of the cylinder over the flat three-torus onto the product manifold
carries the vertical arc through `x` onto the segment over `x`. -/
theorem image_range_arc (x : FlatTorus 3) :
    cylinderDiffeomorph '' range (arc x) =
      ({x} : Set (FlatTorus 3)) ×ˢ (univ : Set (Icc (0 : ℝ) 1)) := by
  rw [range_arc_eq]
  exact image_cylinderOver {x}

end InstantonFloer.TorusAxis
