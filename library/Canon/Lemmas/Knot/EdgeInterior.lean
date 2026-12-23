/-
A point of a subset of a 3-manifold cannot be both an interior point and an edge point of a
smooth surface.
-/
import Canon.Lemmas.Knot.Flattening

/-!
# Interior points and edge points of a surface exclude each other

Let `F` be a subset of a manifold `M` modelled on `ℝ³` and `p` a point of `M`.  If one chart of
the maximal atlas, defined at `p`, carries `F` onto a piece of the plane `y₀ = 0`, then no chart
of the maximal atlas defined at `p` carries `F` onto a piece of the half-plane `y₀ = 0`, `y₁ ≥ 0`
with `p` going to the edge `y₁ = 0`: the change of coordinates between the two charts would
squeeze a plane of tangent vectors into a line.  This file contains lemmas only; the statements
are written with charts, without the notions of `Canon.Knot.Seifert`.
-/

open Set
open scoped Topology Manifold ContDiff

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The change of coordinates between two charts of the maximal atlas of a manifold modelled on
`ℝ³` is differentiable at each point of its domain, and so is its inverse at the image of that
point. -/
theorem differentiableAt_transition
    {φ₁ φ₂ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (h₁ : φ₁ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (h₂ : φ₂ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ (φ₁.symm.trans φ₂).source) :
    DifferentiableAt ℝ (φ₁.symm.trans φ₂) q ∧
      DifferentiableAt ℝ (φ₁.symm.trans φ₂).symm (φ₁.symm.trans φ₂ q) := by
  have hmem : φ₁.symm.trans φ₂ ∈ contDiffGroupoid ∞ (𝓡 3) :=
    StructureGroupoid.compatible_of_mem_maximalAtlas h₁ h₂
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hmem
  obtain ⟨hτ, hτ'⟩ := hmem
  have hτc : ContDiffOn ℝ ∞ (φ₁.symm.trans φ₂) (φ₁.symm.trans φ₂).source := by
    simpa [contDiffPregroupoid] using hτ
  have hτc' : ContDiffOn ℝ ∞ (φ₁.symm.trans φ₂).symm (φ₁.symm.trans φ₂).target := by
    simpa [contDiffPregroupoid] using hτ'
  exact ⟨(hτc.differentiableOn (by simp)).differentiableAt
      ((φ₁.symm.trans φ₂).open_source.mem_nhds hq),
    (hτc'.differentiableOn (by simp)).differentiableAt
      ((φ₁.symm.trans φ₂).open_target.mem_nhds ((φ₁.symm.trans φ₂).map_source hq))⟩

/-- **An interior point of a surface is not an edge point.**  If a chart of the maximal atlas of
`M`, defined at `p`, carries the part of `F` in its domain onto the part of the plane `y₀ = 0` in
its range, and another one carries the part of `F` in its domain onto the part of the half-plane
`y₀ = 0`, `y₁ ≥ 0` in its range, then the second chart does not send `p` to the edge
`y₀ = y₁ = 0` of the half-plane, unless `p` is not in `F` at all. -/
theorem false_of_chart_plane_of_chart_halfPlane {F : Set M} {p : M} (hpF : p ∈ F)
    {φ₁ φ₂ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (h₁ : φ₁ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hp₁ : p ∈ φ₁.source)
    (hF₁ : φ₁ '' (φ₁.source ∩ F) = φ₁.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0})
    (h₂ : φ₂ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hp₂ : p ∈ φ₂.source)
    (hF₂ : φ₂ '' (φ₂.source ∩ F) =
      φ₂.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1})
    (hedge : φ₂ p 1 = 0) : False := by
  have hq : φ₁ p ∈ (φ₁.symm.trans φ₂).source := by
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage]
    exact ⟨φ₁.map_source hp₁, by rw [φ₁.left_inv hp₁]; exact hp₂⟩
  obtain ⟨hd, hd'⟩ := differentiableAt_transition h₁ h₂ hq
  have hτq : φ₁.symm.trans φ₂ (φ₁ p) = φ₂ p := by
    simp [φ₁.left_inv hp₁]
  have hq0 : φ₁ p 0 = 0 := by
    have : φ₁ p ∈ φ₁.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} :=
      hF₁ ▸ mem_image_of_mem φ₁ ⟨hp₁, hpF⟩
    exact this.2
  refine false_of_chart_plane_halfPlane (φ₁.symm.trans φ₂) hq hd hd' (by rw [hτq]; exact hedge) ?_
  filter_upwards [(φ₁.symm.trans φ₂).open_source.mem_nhds hq] with y hy hy0
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    mem_inter_iff, mem_preimage] at hy
  have hy' : y ∈ φ₁ '' (φ₁.source ∩ F) := by
    rw [hF₁]
    exact ⟨hy.1, by rw [Set.mem_ofPred_eq, hy0, hq0]⟩
  obtain ⟨x, ⟨hx, hxF⟩, rfl⟩ := hy'
  have hx₂ : x ∈ φ₂.source := by
    have := hy.2
    rwa [φ₁.left_inv hx] at this
  have : φ₂ x ∈ φ₂.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} :=
    hF₂ ▸ mem_image_of_mem φ₂ ⟨hx₂, hxF⟩
  simpa [φ₁.left_inv hx] using this.2

/-- **Interior points and edge points exclude each other**, in the form used for surfaces with
boundary curve `C`: if near `p ∈ C` some chart of the maximal atlas carries `F` onto a piece of
the plane `y₀ = 0`, then no chart of the maximal atlas defined at `p` carries `F` onto a piece of
the half-plane `y₀ = 0`, `y₁ ≥ 0` and `C` onto the edge `y₀ = y₁ = 0`. -/
theorem false_of_exists_chart_plane_of_exists_chart_halfPlane {F C : Set M} {p : M} (hpC : p ∈ C)
    (h₁ : ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ φ.source ∧
      φ '' (φ.source ∩ F) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0})
    (h₂ : ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ φ.source ∧
      φ '' (φ.source ∩ F) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} ∧
      φ '' (φ.source ∩ C) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0}) :
    False := by
  obtain ⟨φ₁, hφ₁, hp₁, hF₁⟩ := h₁
  obtain ⟨φ₂, hφ₂, hp₂, hF₂, hC₂⟩ := h₂
  have hpe : φ₂ p ∈ φ₂.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} :=
    hC₂ ▸ mem_image_of_mem φ₂ ⟨hp₂, hpC⟩
  have hpF : p ∈ F := by
    have h2 : φ₂ p ∈ φ₂ '' (φ₂.source ∩ F) := by
      rw [hF₂]
      exact ⟨hpe.1, hpe.2.1, le_of_eq hpe.2.2.symm⟩
    obtain ⟨x, ⟨hx, hxF⟩, hxp⟩ := h2
    rwa [← φ₂.injOn hx hp₂ hxp]
  exact false_of_chart_plane_of_chart_halfPlane hpF hφ₁ hp₁ hF₁ hφ₂ hp₂ hF₂ hpe.2.2

end Knot
