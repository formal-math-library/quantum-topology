/-
The flat three-torus with its flat `SO(3)`-bundle as an object of the category of three-manifolds
with non-integral bundles, and the cylinders over it.
-/
import Canon.Lemmas.InstantonFloer.TorusBundleObject
import Canon.Lemmas.InstantonFloer.TorusFlipGluing
import Canon.Lemmas.InstantonFloer.TorusGluing
import Canon.Lemmas.InstantonFloer.TorusManifold

/-!
# The flat three-torus with a non-integral bundle, and its cylinders

* `InstantonFloer.TorusBundle.bundled`: the flat three-torus with the flat `SO(3)`-bundle of
  holonomy the Klein four-group, a closed connected oriented three-manifold with a non-integral
  bundle.
* `InstantonFloer.TorusBundle.cylinder`: the cylinder over it, with the product bundle and the
  two ends at the levels `0` and `1`.
* `InstantonFloer.TorusBundle.isCylinder_cylinder`, `isGluing_cylinder`: it is a cylinder, and
  it is glued from two copies of itself.
* `InstantonFloer.TorusBundle.flipCylinder`: the same cylinder and bundle, with the outgoing end
  identified through the flip of the torus and of the bundle.
* `InstantonFloer.TorusBundle.not_equiv_cylinder_flipCylinder`,
  `not_isCylinder_flipCylinder`: the flipped cylinder is not equivalent to the cylinder, and it
  is not a cylinder.
* `InstantonFloer.TorusBundle.twistCylinder`, `equiv_cylinder_twistCylinder`,
  `isCylinder_twistCylinder`: the cylinder with both ends identified through the twist of the
  bundle, a different triple that is equivalent to the cylinder and is a cylinder.
* `InstantonFloer.TorusBundle.isGluing_cylinder_flipCylinder`,
  `not_isGluing_cylinder_cylinder_flipCylinder`: the cylinder followed by the flipped cylinder
  is the flipped cylinder, and two cylinders do not glue to the flipped cylinder.
-/

open Set MulOpposite
open scoped Manifold ContDiff
open Manifold (FlatTorus)
open Manifold.ProdOverHalfSpace

noncomputable section

namespace InstantonFloer.TorusBundle

open InstantonFloer.OrientedCylinder

/-- The flat three-torus with the flat `SO(3)`-bundle of holonomy the Klein four-group: a
closed connected oriented three-manifold with a non-integral bundle. -/
def bundled : BundledThreeManifold where
  toOrientedThreeManifold := TorusAxis.manifold
  P := bundle
  isNonIntegral := exists_isTransverseSurface_odd

/-- The cylinder over the flat three-torus with its flat bundle: the oriented cylinder
`[0, 1] × ℝ³ / ℤ³`, the product of the segment with the bundle, and the two copies of the
bundle at the levels `0` and `1`. -/
def cylinder : BundledCobordism bundled bundled where
  toOrientedCobordism := TorusAxis.cylinder
  P := cylinderBundle
  Φ := cylinderEnds
  continuous_Φ := continuous_cylinderEnds
  proj_Φ := by
    rintro (q | q)
    · exact (TorusAxis.cylinder_incl_inl (proj q)).symm
    · exact (TorusAxis.cylinder_incl_inr (proj q)).symm
  Φ_smul g q := cylinderEnds_smul (op g) q

/-- The incoming copy of the bundle in the cylinder is its copy at the level `0`. -/
theorem cylinder_Φ_inl (p : Total) : cylinder.Φ (Sum.inl p) = ((⊥ : Icc (0 : ℝ) 1), p) :=
  rfl

/-- The outgoing copy of the bundle in the cylinder is its copy at the level `1`. -/
theorem cylinder_Φ_inr (p : Total) : cylinder.Φ (Sum.inr p) = ((⊤ : Icc (0 : ℝ) 1), p) :=
  rfl

/-- **The cylinder is a cylinder**: by the diffeomorphism `(t, y) ↦ (y, t)` of the base and the
projection `(t, p) ↦ p` of the product bundle onto the bundle. -/
theorem isCylinder_cylinder : cylinder.IsCylinder :=
  ⟨TorusAxis.cylinderDiffeomorph, TorusAxis.isCylinder_cylinder,
    fun p : Icc (0 : ℝ) 1 × Total => p.2, continuous_snd, fun _ => rfl, fun _ _ => rfl, by
      rintro (q | q) <;> rfl⟩

/-- The lower half of the segment starts at its bottom. -/
theorem segMap_lower_bot : segMap 0 (1 / 2) (⊥ : Icc (0 : ℝ) 1) = ⊥ := by
  refine Subtype.ext ?_
  rw [coe_segMap IntervalOverPoint.lowerHalf_mem]
  change (0 : ℝ) + 1 / 2 * 0 = 0
  norm_num

/-- The upper half of the segment ends at its top. -/
theorem segMap_upper_top : segMap (1 / 2) (1 / 2) (⊤ : Icc (0 : ℝ) 1) = ⊤ := by
  refine Subtype.ext ?_
  rw [coe_segMap IntervalOverPoint.upperHalf_mem]
  change (1 : ℝ) / 2 + 1 / 2 * 1 = 1
  norm_num

/-- The lower half of the segment ends where the upper half starts. -/
theorem segMap_lower_top :
    segMap 0 (1 / 2) (⊤ : Icc (0 : ℝ) 1) = segMap (1 / 2) (1 / 2) (⊥ : Icc (0 : ℝ) 1) := by
  refine Subtype.ext ?_
  rw [coe_segMap IntervalOverPoint.lowerHalf_mem,
    coe_segMap IntervalOverPoint.upperHalf_mem]
  change (0 : ℝ) + 1 / 2 * 1 = 1 / 2 + 1 / 2 * 0
  norm_num

/-- An affine map of the segment, pushed back into the segment, is continuous. -/
theorem continuous_segMap (a c : ℝ) : Continuous (segMap a c) :=
  continuous_projIcc.comp (continuous_const.add (continuous_const.mul continuous_subtype_val))

/-- **The cylinder is glued from two copies of itself**: the first onto the lower half by
`(t, p) ↦ (t / 2, p)`, the second onto the upper half by `(t, p) ↦ ((1 + t) / 2, p)`. -/
theorem isGluing_cylinder : cylinder.IsGluing cylinder cylinder := by
  refine ⟨lowerHalf, upperHalf, TorusAxis.isGluing_cylinder,
    fun p : Icc (0 : ℝ) 1 × Total => (segMap 0 (1 / 2) p.1, p.2),
    fun p : Icc (0 : ℝ) 1 × Total => (segMap (1 / 2) (1 / 2) p.1, p.2),
    ((continuous_segMap _ _).comp continuous_fst).prodMk continuous_snd,
    ((continuous_segMap _ _).comp continuous_fst).prodMk continuous_snd,
    fun p => (affineMap_ofProd 0 (1 / 2) (p.1, proj p.2)).symm,
    fun p => (affineMap_ofProd (1 / 2) (1 / 2) (p.1, proj p.2)).symm,
    fun _ _ => rfl, fun _ _ => rfl, fun q => ?_, fun q => ?_, fun q => ?_⟩
  · exact congrArg (fun t => (t, q)) segMap_lower_bot
  · exact congrArg (fun t => (t, q)) segMap_upper_top
  · exact congrArg (fun t => (t, q)) segMap_lower_top

/-- The cylinder over the flat three-torus with its flat bundle whose outgoing end is
identified through the flip: the oriented cylinder with the flipped outgoing end, the product
bundle, the copy of the bundle at the level `0` and its flipped copy at the level `1`. -/
def flipCylinder : BundledCobordism bundled bundled where
  toOrientedCobordism := TorusAxis.flipCylinder
  P := cylinderBundle
  Φ := flipEnds
  continuous_Φ := continuous_flipEnds
  proj_Φ := by
    rintro (q | q)
    · exact (TorusAxis.flipCylinder_incl_inl (proj q)).symm
    · exact (TorusAxis.flipCylinder_incl_inr (proj q)).symm
  Φ_smul g q := flipEnds_smul (op g) q

/-- **The flipped cylinder is not equivalent to the cylinder**: their oriented cobordisms are
not isomorphic. -/
theorem not_equiv_cylinder_flipCylinder : ¬ cylinder.Equiv flipCylinder := by
  rintro ⟨ψ, -⟩
  exact TorusAxis.not_nonempty_iso_cylinder_flipCylinder ⟨ψ⟩

/-- **The flipped cylinder is not a cylinder.** -/
theorem not_isCylinder_flipCylinder : ¬ flipCylinder.IsCylinder := by
  rintro ⟨ψ, hψ, -⟩
  exact TorusAxis.not_isCylinder_flipCylinder ψ hψ

/-- **The cylinder followed by the flipped cylinder is the flipped cylinder**: the flipped
cylinder is glued from the cylinder, onto the lower half, and the flipped cylinder, onto the
upper half, with the same two maps of the product bundle as for two cylinders. -/
theorem isGluing_cylinder_flipCylinder :
    BundledCobordism.IsGluing cylinder flipCylinder flipCylinder := by
  refine ⟨lowerHalf, upperHalf, TorusAxis.isGluing_flipCylinder,
    fun p : Icc (0 : ℝ) 1 × Total => (segMap 0 (1 / 2) p.1, p.2),
    fun p : Icc (0 : ℝ) 1 × Total => (segMap (1 / 2) (1 / 2) p.1, p.2),
    ((continuous_segMap _ _).comp continuous_fst).prodMk continuous_snd,
    ((continuous_segMap _ _).comp continuous_fst).prodMk continuous_snd,
    fun p => (affineMap_ofProd 0 (1 / 2) (p.1, proj p.2)).symm,
    fun p => (affineMap_ofProd (1 / 2) (1 / 2) (p.1, proj p.2)).symm,
    fun _ _ => rfl, fun _ _ => rfl, fun q => ?_, fun q => ?_, fun q => ?_⟩
  · exact congrArg (fun t => (t, q)) segMap_lower_bot
  · exact congrArg (fun t => (t, flipMap q)) segMap_upper_top
  · exact congrArg (fun t => (t, q)) segMap_lower_top

/-- **Two cylinders do not glue to the flipped cylinder.** -/
theorem not_isGluing_cylinder_cylinder_flipCylinder :
    ¬ BundledCobordism.IsGluing cylinder cylinder flipCylinder := by
  rintro ⟨j₁, j₂, h, -⟩
  exact TorusAxis.not_isGluing_cylinder_cylinder_flipCylinder j₁ j₂ h

/-- The cylinder over the flat three-torus with its flat bundle whose two ends are both
identified through the twist of the bundle: the oriented cylinder, the product bundle, and the
twisted copies of the bundle at the levels `0` and `1`. -/
def twistCylinder : BundledCobordism bundled bundled where
  toOrientedCobordism := TorusAxis.cylinder
  P := cylinderBundle
  Φ := twistEnds
  continuous_Φ := continuous_twistEnds
  proj_Φ := by
    rintro (q | q)
    · exact (TorusAxis.cylinder_incl_inl (proj q)).symm
    · exact (TorusAxis.cylinder_incl_inr (proj q)).symm
  Φ_smul g q := twistEnds_smul (op g) q

/-- **The twisted cylinder is equivalent to the cylinder**: by the identity of the oriented
cylinder and the bundle map `(t, p) ↦ (t, twist p)`, with no point removed. -/
theorem equiv_cylinder_twistCylinder : cylinder.Equiv twistCylinder :=
  ⟨OrientedCobordism.Iso.refl _, ∅, finite_empty, empty_disjoint _,
    fun p : Icc (0 : ℝ) 1 × Total => (p.1, twist p.2),
    (continuous_fst.prodMk (continuous_twist.comp continuous_snd)).continuousOn,
    fun _ _ => rfl, fun g p _ => congrArg (Prod.mk p.1) (twist_smul (op g) p.2), by
      rintro (q | q) <;> rfl⟩

/-- **The twisted cylinder is a cylinder**: by the diffeomorphism `(t, y) ↦ (y, t)` of the base
and the bundle map `(t, p) ↦ twist p`. -/
theorem isCylinder_twistCylinder : twistCylinder.IsCylinder :=
  ⟨TorusAxis.cylinderDiffeomorph, TorusAxis.isCylinder_cylinder,
    fun p : Icc (0 : ℝ) 1 × Total => twist p.2, continuous_twist.comp continuous_snd,
    fun _ => rfl, fun g p => twist_smul (op g) p.2, by
      rintro (q | q) <;> exact twist_twist q⟩

end InstantonFloer.TorusBundle
