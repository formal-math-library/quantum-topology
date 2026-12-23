/-
The round cylinder, a horizontal plane across it, and the circle in which they meet.
-/
import Canon.Geometry.Manifold.RegularValueOn
import Canon.Lemmas.Links2.ThreeManifold.HopfDiscs
import Canon.Lemmas.Surface.Curve
import Canon.Published2.BoundingDiscs

/-!
# The round cylinder and a horizontal plane

The functions `radial` and `height` on space have the round cylinder and the horizontal planes
among their levels.  The level `radial = 1` is transverse to the levels of `height` and meets each
of them in a circle that is essential in the cylinder and bounds a flat disc in the inside of it.
-/

namespace Published2.SweepoutLabelSanity

open BoundingDiscs Manifold3.WeakReducibilityTest
open Set Metric Topology
open scoped Manifold ContDiff

/-- The square of the distance from the vertical axis. -/
def radial (q : E3) : ℝ := q 0 ^ 2 + q 1 ^ 2

/-- The height. -/
def height (q : E3) : ℝ := q 2

/-- The round cylinder about the vertical axis is transverse to every horizontal plane. -/
theorem isRegularValueOn_radial_height (t : ℝ) : Manifold.IsRegularValueOn (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
    (fun q : E3 => (radial q, height q)) (1, t) univ := by
  intro x _ hx
  have h0 : x 0 ^ 2 + x 1 ^ 2 = 1 := congrArg Prod.fst hx
  have h1 : HasFDerivAt radial ((2 * x 0) • (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) +
      (2 * x 1) • (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ)) x := by
    have h := (((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2).add
      (((EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2)
    refine HasFDerivAt.congr_fderiv (f := radial) h ?_
    ext v
    simp
  have h2 : HasFDerivAt height (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).hasFDerivAt
  refine ⟨(h1.prodMk h2).differentiableAt.mdifferentiableAt, fun y => ?_⟩
  rw [mfderiv_eq_fderiv, (h1.prodMk h2).fderiv]
  refine ⟨(!₂[y.1 * x 0 / 2, y.1 * x 1 / 2, y.2] : E3), Prod.ext ?_ rfl⟩
  change 2 * x 0 * (y.1 * x 0 / 2) + 2 * x 1 * (y.1 * x 1 / 2) = y.1
  linear_combination y.1 * h0

/-- The square of the distance from the vertical axis is the squared length of the shadow. -/
theorem radial_eq (q : E3) : radial q = ‖shadow 0 q‖ ^ 2 := by
  rw [norm_shadow_sq, sub_zero, radial]

/-- The round cylinder is the boundary of the solid cylinder. -/
theorem radial_preimage : radial ⁻¹' {1} = frontier (cylinder 0) := by
  rw [(frontier_cylinder 0).2]
  ext q
  rw [mem_preimage, mem_preimage, mem_sphere_zero_iff_norm, mem_singleton_iff, radial_eq]
  exact pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero

/-- The shadow of the points of the flat disc. -/
theorem shadow_flat (z : ℂ) : shadow 0 (flat 0 0 z) = z := by
  simp [shadow, flat, param, Complex.re_add_im]

/-- The round cylinder meets the horizontal plane in the unit circle. -/
theorem flat_image_sphere : flat 0 0 '' sphere 0 1 = radial ⁻¹' {1} ∩ height ⁻¹' {0} := by
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨?_, by simp [height, flat, param]⟩
    rw [radial_preimage, (frontier_cylinder 0).2, mem_preimage, shadow_flat]
    exact hz
  · rintro ⟨h1, h2⟩
    refine ⟨shadow 0 q, ?_, ?_⟩
    · rw [radial_preimage, (frontier_cylinder 0).2] at h1
      exact h1
    · have h2' : q 2 = 0 := h2
      ext i
      fin_cases i <;> simp [shadow, flat, param, h2']

/-- The unit circle in the horizontal plane bounds a disc in the inside of the cylinder. -/
theorem boundsDiscIn_inside : BoundsDiscIn {q | radial q < 1} (flat 0 0 '' sphere 0 1) := by
  refine ⟨flat 0 0 '' closedBall 0 1, HopfDiscs.isSmoothDisc_flat 0 0, fun q hq => ?_⟩
  obtain ⟨hsub, hfr, -⟩ := flat_cylinder 0 0
  refine lt_of_le_of_ne ?_ fun h => hq.2 (hfr.subset ⟨hq.1, radial_preimage.subset h⟩)
  simpa [cylinder, radial] using hsub hq.1

/-- The unit circle in the horizontal plane is essential in the cylinder. -/
theorem not_boundsDisk_cylinder : ¬ Surface.BoundsDisk (X := ↥(radial ⁻¹' {1}))
    (Subtype.val ⁻¹' (flat 0 0 '' sphere 0 1)) := by
  rw [radial_preimage]
  convert (flat_cylinder 0 0).2.2 using 2
  ext x
  rw [mem_preimage, ← (flat_cylinder 0 0).2.1]
  exact ⟨fun h => h.1, fun h => ⟨h, x.2⟩⟩

/-- A curve that bounds a smooth disc and lies on a subset is a simple closed curve of it. -/
theorem isSimpleClosedCurve_of_boundsDiscIn {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] {U C P : Set M} (h : BoundsDiscIn U C)
    (hC : C ⊆ P) : Surface.IsSimpleClosedCurve (X := ↥P) (Subtype.val ⁻¹' C) := by
  obtain ⟨D, ⟨f, ⟨W, -, hBW, hf⟩, hinj, -, rfl, rfl⟩, -⟩ := h
  have hc : Continuous fun u : Circle => f u :=
    (hf.continuousOn.mono hBW).comp_continuous continuous_subtype_val
      fun u => mem_closedBall_zero_iff.2 u.norm_coe.le
  have hm : ∀ u : Circle, f u ∈ P := fun u => hC (mem_image_of_mem f u.2)
  convert Surface.isSimpleClosedCurve_range_of_injective
    (⟨fun u => ⟨f u, hm u⟩, hc.subtype_mk _⟩ : C(Circle, ↥P)) fun u v h =>
      Circle.ext (hinj (mem_closedBall_zero_iff.2 u.norm_coe.le)
        (mem_closedBall_zero_iff.2 v.norm_coe.le) (congrArg Subtype.val h)) using 1
  ext x
  exact ⟨fun ⟨z, hz, hx⟩ => ⟨⟨z, hz⟩, Subtype.ext hx⟩,
    fun ⟨u, hu⟩ => ⟨u, u.2, congrArg Subtype.val hu⟩⟩

end Published2.SweepoutLabelSanity
