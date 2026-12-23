/-
Straightening charts of the three-sphere for the pages of the open book of the great circle.
-/
import Canon.Lemmas.Knot.OpenBook
import Canon.Lemmas.Manifold.SphereChart
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold.ChartTransport
import Canon.Lemmas.Knot.EdgeInterior

/-!
# The pages of the open book are smooth surfaces bounded by the axis

Every page of the open book of the great circle `z₂ = 0` of the three-sphere is a closed half of
a great two-sphere.  It shows, with explicit charts of the
maximal atlas of the three-sphere, that

* near each of its points off the axis, a page is carried by a chart onto a piece of the plane
  `y₀ = 0` (`Knot.OpenBook.exists_chart_page_of_not_mem_axis`);
* near each point of the axis, a page is carried by a chart onto a piece of the half-plane
  `y₀ = 0`, `y₁ ≥ 0`, and the axis onto a piece of its edge `y₀ = y₁ = 0`
  (`Knot.OpenBook.exists_chart_page_of_mem_axis`).

The charts are central projections of open hemispheres, composed with isometries of the sphere.

By contrast the great two-sphere `x₃ = 0`, which also contains the axis, is a smooth surface
without boundary at the points of the axis (`Knot.OpenBook.exists_chart_greatSphere_of_mem_axis`),
so no chart carries it onto a half-plane with the axis on the edge
(`Knot.OpenBook.not_exists_chart_greatSphere_halfPlane`).
-/

open scoped Manifold ContDiff
open Metric Module Manifold

noncomputable section

namespace Knot.OpenBook

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The page at the angle `1` is the closed half `x₂ ≥ 0` of the great two-sphere `x₃ = 0`. -/
theorem mem_page_one_iff {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    x ∈ page 1 ↔ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧ 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 2 := by
  constructor
  · rintro ⟨r, hr, h⟩
    have h2 := congrArg Complex.re h
    have h3 := congrArg Complex.im h
    simp at h2 h3
    exact ⟨h3, h2 ▸ hr⟩
  · rintro ⟨h3, h2⟩
    refine ⟨(x : EuclideanSpace ℝ (Fin 4)) 2, h2, ?_⟩
    apply Complex.ext <;> simp [h3]

/-- The rotation `(z₁, z₂) ↦ (z₁, θ z₂)` multiplies the second complex coordinate by `θ`. -/
theorem z₂_rotLastTwo (θ : Circle) (x : EuclideanSpace ℝ (Fin 4)) :
    z₂ (rotLastTwo θ x) = θ * z₂ x := by
  apply Complex.ext
  · simp
  · simp
    ring

/-- The rotation `(z₁, z₂) ↦ (z₁, θ z₂)` of the three-sphere preserves the axis. -/
theorem rotLastTwo_mem_axis_iff (θ : Circle) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    sphereDiffeomorph (n := 3) (rotLastTwo θ) x ∈ axis ↔ x ∈ axis := by
  change z₂ (rotLastTwo θ (x : EuclideanSpace ℝ (Fin 4))) = 0 ↔
    z₂ (x : EuclideanSpace ℝ (Fin 4)) = 0
  rw [z₂_rotLastTwo]
  simp

/-- The rotation `(z₁, z₂) ↦ (z₁, θ z₂)` of the three-sphere carries the page at `θ'` to the
page at `θ * θ'`. -/
theorem rotLastTwo_mem_page_iff (θ θ' : Circle) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    sphereDiffeomorph (n := 3) (rotLastTwo θ) x ∈ page (θ * θ') ↔ x ∈ page θ' := by
  change (∃ r : ℝ, 0 ≤ r ∧ z₂ (rotLastTwo θ (x : EuclideanSpace ℝ (Fin 4))) =
      r • ((θ * θ' : Circle) : ℂ)) ↔
    ∃ r : ℝ, 0 ≤ r ∧ z₂ (x : EuclideanSpace ℝ (Fin 4)) = r • (θ' : ℂ)
  have h : ∀ r : ℝ, z₂ (rotLastTwo θ (x : EuclideanSpace ℝ (Fin 4))) =
      r • ((θ * θ' : Circle) : ℂ) ↔ z₂ (x : EuclideanSpace ℝ (Fin 4)) = r • (θ' : ℂ) := by
    intro r
    rw [z₂_rotLastTwo, Circle.coe_mul, ← mul_smul_comm]
    exact (mul_right_injective₀ (Circle.coe_ne_zero θ)).eq_iff
  simp only [h]

/-- The rotation `(z₁, z₂) ↦ (z₁, θ z₂)` of the three-sphere maps the axis onto itself. -/
theorem image_rotLastTwo_axis (θ : Circle) :
    sphereDiffeomorph (n := 3) (rotLastTwo θ) '' axis = axis := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (rotLastTwo_mem_axis_iff θ).2 hy
  · intro hx
    refine ⟨(sphereDiffeomorph (n := 3) (rotLastTwo θ)).symm x, ?_,
      Diffeomorph.apply_symm_apply _ x⟩
    rw [← rotLastTwo_mem_axis_iff θ, Diffeomorph.apply_symm_apply]
    exact hx

/-- The rotation `(z₁, z₂) ↦ (z₁, θ z₂)` of the three-sphere maps the page at `θ'` onto the page
at `θ * θ'`. -/
theorem image_rotLastTwo_page (θ θ' : Circle) :
    sphereDiffeomorph (n := 3) (rotLastTwo θ) '' page θ' = page (θ * θ') := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (rotLastTwo_mem_page_iff θ θ').2 hy
  · intro hx
    refine ⟨(sphereDiffeomorph (n := 3) (rotLastTwo θ)).symm x, ?_,
      Diffeomorph.apply_symm_apply _ x⟩
    rw [← rotLastTwo_mem_page_iff θ θ', Diffeomorph.apply_symm_apply]
    exact hx

/-- Near a point of the open hemisphere `x₀ > 0`, the gnomonic chart carries the closed half
`x₂ ≥ 0` of the great two-sphere `x₁ = 0` onto the half-plane `y₀ = 0`, `y₁ ≥ 0`, and the great
circle `x₁ = x₂ = 0` onto its edge. -/
theorem exists_chart_halfSphere_of_pos {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : 0 < (p : EuclideanSpace ℝ (Fin 4)) 0) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      p ∈ φ.source ∧
      φ '' (φ.source ∩ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 ∧ 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 2}) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} ∧
      φ '' (φ.source ∩ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 2 = 0}) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} :=
  ⟨gnomonicChart, gnomonicChart_mem_maximalAtlas ∞, hp, gnomonicChart_image_halfSphere,
    gnomonicChart_image_greatCircle⟩

/-- Near a point of the open hemisphere `x₂ > 0`, some chart carries the closed half `x₀ ≥ 0` of
the great two-sphere `x₁ = 0` onto the half-plane `y₀ = 0`, `y₁ ≥ 0`, and the great circle
`x₀ = x₁ = 0` onto its edge. -/
theorem exists_chart_halfSphere_of_pos_two {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : 0 < (p : EuclideanSpace ℝ (Fin 4)) 2) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      p ∈ φ.source ∧
      φ '' (φ.source ∩ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 ∧ 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 0}) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} ∧
      φ '' (φ.source ∩ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 0 = 0}) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} := by
  have hq : 0 < (((sphereDiffeomorph (n := 3) swapZeroTwo).symm p :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 0 := by
    simpa [swapZeroTwo_symm, swapZeroTwo_apply] using hp
  refine exists_chart_image_eq_and_of_diffeomorph (sphereDiffeomorph (n := 3) swapZeroTwo) le_top
    (Diffeomorph.apply_symm_apply _ p) ?_ ?_ (exists_chart_halfSphere_of_pos hq)
  · rw [sphereDiffeomorph_image]
    ext x
    simp [swapZeroTwo_symm, swapZeroTwo_apply]
  · rw [sphereDiffeomorph_image]
    ext x
    simp [swapZeroTwo_symm, swapZeroTwo_apply]

/-- A point of the great circle `x₀ = x₁ = 0` is carried into the open hemisphere `x₂ > 0` by the
inverse of a rotation `(z₁, z₂) ↦ (z₁, θ z₂)`. -/
theorem exists_rotLastTwo_symm_pos_two {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h0 : (p : EuclideanSpace ℝ (Fin 4)) 0 = 0) (h1 : (p : EuclideanSpace ℝ (Fin 4)) 1 = 0) :
    ∃ θ : Circle, 0 < (((sphereDiffeomorph (n := 3) (rotLastTwo θ)).symm p :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 2 := by
  have hz₁ : z₁ (p : EuclideanSpace ℝ (Fin 4)) = 0 := by
    apply Complex.ext <;> simp [h0, h1]
  have hz₂ : ‖z₂ (p : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
    have h := sq_add_sq_of_mem_sphere p
    rw [hz₁, norm_zero] at h
    have h' : ‖z₂ (p : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by linarith
    nlinarith [norm_nonneg (z₂ (p : EuclideanSpace ℝ (Fin 4)))]
  obtain ⟨θ, hθ⟩ : ∃ θ : Circle, (θ : ℂ) = z₂ (p : EuclideanSpace ℝ (Fin 4)) :=
    ⟨⟨z₂ (p : EuclideanSpace ℝ (Fin 4)), mem_sphere_zero_iff_norm.2 hz₂⟩, rfl⟩
  refine ⟨θ, ?_⟩
  rw [coe_sphereDiffeomorph_symm, rotLastTwo_symm_apply, ← z₂_re, z₂_rotLastTwo, Circle.coe_inv,
    ← hθ, inv_mul_cancel₀ (Circle.coe_ne_zero θ)]
  simp

/-- Near a point of the great circle `x₀ = x₁ = 0`, some chart carries the closed half `x₀ ≥ 0`
of the great two-sphere `x₁ = 0` onto the half-plane `y₀ = 0`, `y₁ ≥ 0`, and the great circle
onto its edge. -/
theorem exists_chart_halfSphere_of_eq_zero {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h0 : (p : EuclideanSpace ℝ (Fin 4)) 0 = 0) (h1 : (p : EuclideanSpace ℝ (Fin 4)) 1 = 0) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      p ∈ φ.source ∧
      φ '' (φ.source ∩ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 ∧ 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 0}) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} ∧
      φ '' (φ.source ∩ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 0 = 0}) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} := by
  obtain ⟨θ, hq⟩ := exists_rotLastTwo_symm_pos_two h0 h1
  refine exists_chart_image_eq_and_of_diffeomorph (sphereDiffeomorph (n := 3) (rotLastTwo θ))
    le_top (Diffeomorph.apply_symm_apply _ p) ?_ ?_ (exists_chart_halfSphere_of_pos_two hq)
  · rw [sphereDiffeomorph_image]
    ext x
    simp [rotLastTwo_symm_apply]
  · rw [sphereDiffeomorph_image]
    ext x
    simp [rotLastTwo_symm_apply]

/-- Near each point of the axis some chart of the three-sphere carries the page at the angle `1`
onto the half-plane `y₀ = 0`, `y₁ ≥ 0` and the axis onto its edge `y₀ = y₁ = 0`. -/
theorem exists_chart_page_one_of_mem_axis {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : p ∈ axis) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      p ∈ φ.source ∧
      φ '' (φ.source ∩ page 1) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} ∧
      φ '' (φ.source ∩ axis) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} := by
  obtain ⟨h2, h3⟩ := mem_axis_iff.1 hp
  have hq0 : (((sphereDiffeomorph (n := 3) swapPairs).symm p :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    simpa [swapPairs_symm, swapPairs_apply] using h2
  have hq1 : (((sphereDiffeomorph (n := 3) swapPairs).symm p :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 1 = 0 := by
    simpa [swapPairs_symm, swapPairs_apply] using h3
  refine exists_chart_image_eq_and_of_diffeomorph (sphereDiffeomorph (n := 3) swapPairs) le_top
    (Diffeomorph.apply_symm_apply _ p) ?_ ?_ (exists_chart_halfSphere_of_eq_zero hq0 hq1)
  · rw [sphereDiffeomorph_image]
    ext x
    rw [mem_page_one_iff]
    simp [swapPairs_symm, swapPairs_apply]
  · rw [sphereDiffeomorph_image]
    ext x
    rw [mem_axis_iff]
    simp [swapPairs_symm, swapPairs_apply, and_comm]

/-- Near each point of the axis some chart of the maximal atlas of the three-sphere carries the
page at `θ` onto the half-plane `y₀ = 0`, `y₁ ≥ 0` and the axis onto its edge `y₀ = y₁ = 0`: the
page is a smooth surface with boundary curve the axis. -/
theorem exists_chart_page_of_mem_axis (θ : Circle)
    {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : p ∈ axis) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      p ∈ φ.source ∧
      φ '' (φ.source ∩ page θ) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} ∧
      φ '' (φ.source ∩ axis) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} := by
  have hq : (sphereDiffeomorph (n := 3) (rotLastTwo θ)).symm p ∈ axis := by
    rw [← rotLastTwo_mem_axis_iff θ, Diffeomorph.apply_symm_apply]
    exact hp
  refine exists_chart_image_eq_and_of_diffeomorph (sphereDiffeomorph (n := 3) (rotLastTwo θ))
    le_top (Diffeomorph.apply_symm_apply _ p) ?_ (image_rotLastTwo_axis θ)
    (exists_chart_page_one_of_mem_axis hq)
  rw [image_rotLastTwo_page, mul_one]

/-- Near a point of the open hemisphere `x₀ > 0`, the gnomonic chart carries the closed half
`x₀ ≥ 0` of the great two-sphere `x₁ = 0` onto the plane `y₀ = 0`. -/
theorem exists_chart_hemisphere_of_pos {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : 0 < (p : EuclideanSpace ℝ (Fin 4)) 0) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      p ∈ φ.source ∧
      φ '' (φ.source ∩ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 ∧ 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 0}) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} :=
  ⟨gnomonicChart, gnomonicChart_mem_maximalAtlas ∞, hp, gnomonicChart_image_hemisphere⟩

/-- Near each point of the page at the angle `1` off the axis, some chart of the three-sphere
carries the page onto the plane `y₀ = 0`. -/
theorem exists_chart_page_one_of_not_mem_axis {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : p ∈ page 1 \ axis) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      p ∈ φ.source ∧
      φ '' (φ.source ∩ page 1) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := by
  obtain ⟨h3, h2⟩ := mem_page_one_iff.1 hp.1
  have h2' : 0 < (p : EuclideanSpace ℝ (Fin 4)) 2 :=
    lt_of_le_of_ne h2 fun h => hp.2 (mem_axis_iff.2 ⟨h.symm, h3⟩)
  have hq : 0 < (((sphereDiffeomorph (n := 3) swapPairs).symm p :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 0 := by
    simpa [swapPairs_symm, swapPairs_apply] using h2'
  refine exists_chart_image_eq_of_diffeomorph (sphereDiffeomorph (n := 3) swapPairs) le_top
    (Diffeomorph.apply_symm_apply _ p) ?_ (exists_chart_hemisphere_of_pos hq)
  rw [sphereDiffeomorph_image]
  ext x
  rw [mem_page_one_iff]
  simp [swapPairs_symm, swapPairs_apply]

/-- Near each of its points off the axis, some chart of the maximal atlas of the three-sphere
carries the page at `θ` onto the plane `y₀ = 0`: the page is a smooth surface without boundary
there. -/
theorem exists_chart_page_of_not_mem_axis (θ : Circle)
    {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : p ∈ page θ \ axis) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      p ∈ φ.source ∧
      φ '' (φ.source ∩ page θ) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := by
  have hq : (sphereDiffeomorph (n := 3) (rotLastTwo θ)).symm p ∈ page 1 \ axis := by
    constructor
    · rw [← rotLastTwo_mem_page_iff θ 1, Diffeomorph.apply_symm_apply, mul_one]
      exact hp.1
    · rw [← rotLastTwo_mem_axis_iff θ, Diffeomorph.apply_symm_apply]
      exact hp.2
  refine exists_chart_image_eq_of_diffeomorph (sphereDiffeomorph (n := 3) (rotLastTwo θ))
    le_top (Diffeomorph.apply_symm_apply _ p) ?_ (exists_chart_page_one_of_not_mem_axis hq)
  rw [image_rotLastTwo_page, mul_one]

/-- Near a point of the open hemisphere `x₀ > 0`, the gnomonic chart carries the great two-sphere
`x₁ = 0` onto the plane `y₀ = 0`. -/
theorem exists_chart_greatSphere_of_pos {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : 0 < (p : EuclideanSpace ℝ (Fin 4)) 0) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      p ∈ φ.source ∧
      φ '' (φ.source ∩ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 1 = 0}) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} :=
  ⟨gnomonicChart, gnomonicChart_mem_maximalAtlas ∞, hp, gnomonicChart_image_greatSphere⟩

/-- Near a point of the open hemisphere `x₂ > 0`, some chart carries the great two-sphere
`x₁ = 0` onto the plane `y₀ = 0`. -/
theorem exists_chart_greatSphere_of_pos_two {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : 0 < (p : EuclideanSpace ℝ (Fin 4)) 2) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      p ∈ φ.source ∧
      φ '' (φ.source ∩ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 1 = 0}) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := by
  have hq : 0 < (((sphereDiffeomorph (n := 3) swapZeroTwo).symm p :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 0 := by
    simpa [swapZeroTwo_symm, swapZeroTwo_apply] using hp
  refine exists_chart_image_eq_of_diffeomorph (sphereDiffeomorph (n := 3) swapZeroTwo) le_top
    (Diffeomorph.apply_symm_apply _ p) ?_ (exists_chart_greatSphere_of_pos hq)
  rw [sphereDiffeomorph_image]
  ext x
  simp [swapZeroTwo_symm, swapZeroTwo_apply]

/-- Near a point of the great circle `x₀ = x₁ = 0`, some chart carries the great two-sphere
`x₁ = 0` onto the plane `y₀ = 0`. -/
theorem exists_chart_greatSphere_of_eq_zero {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h0 : (p : EuclideanSpace ℝ (Fin 4)) 0 = 0) (h1 : (p : EuclideanSpace ℝ (Fin 4)) 1 = 0) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      p ∈ φ.source ∧
      φ '' (φ.source ∩ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 1 = 0}) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := by
  obtain ⟨θ, hq⟩ := exists_rotLastTwo_symm_pos_two h0 h1
  refine exists_chart_image_eq_of_diffeomorph (sphereDiffeomorph (n := 3) (rotLastTwo θ))
    le_top (Diffeomorph.apply_symm_apply _ p) ?_ (exists_chart_greatSphere_of_pos_two hq)
  rw [sphereDiffeomorph_image]
  ext x
  simp [rotLastTwo_symm_apply]

/-- Near each point of the axis some chart of the maximal atlas of the three-sphere carries the
great two-sphere `x₃ = 0`, which contains the axis, onto the plane `y₀ = 0`: this sphere is a
smooth surface without boundary at the points of the axis. -/
theorem exists_chart_greatSphere_of_mem_axis {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : p ∈ axis) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      p ∈ φ.source ∧
      φ '' (φ.source ∩ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 3 = 0}) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := by
  obtain ⟨h2, h3⟩ := mem_axis_iff.1 hp
  have hq0 : (((sphereDiffeomorph (n := 3) swapPairs).symm p :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    simpa [swapPairs_symm, swapPairs_apply] using h2
  have hq1 : (((sphereDiffeomorph (n := 3) swapPairs).symm p :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 1 = 0 := by
    simpa [swapPairs_symm, swapPairs_apply] using h3
  refine exists_chart_image_eq_of_diffeomorph (sphereDiffeomorph (n := 3) swapPairs) le_top
    (Diffeomorph.apply_symm_apply _ p) ?_ (exists_chart_greatSphere_of_eq_zero hq0 hq1)
  rw [sphereDiffeomorph_image]
  ext x
  simp [swapPairs_symm, swapPairs_apply]

/-- The great two-sphere `x₃ = 0` contains the axis but is not a surface with boundary curve the
axis: at no point of the axis does a chart of the maximal atlas carry the sphere onto the
half-plane `y₀ = 0`, `y₁ ≥ 0` and the axis onto its edge. -/
theorem not_exists_chart_greatSphere_halfPlane {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : p ∈ axis) :
    ¬ ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      p ∈ φ.source ∧
      φ '' (φ.source ∩ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 3 = 0}) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} ∧
      φ '' (φ.source ∩ axis) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} := by
  intro h
  exact false_of_exists_chart_plane_of_exists_chart_halfPlane hp
    (exists_chart_greatSphere_of_mem_axis hp) h

end Knot.OpenBook
