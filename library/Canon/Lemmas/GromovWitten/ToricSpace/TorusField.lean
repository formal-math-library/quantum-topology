/-
The torus field on the domain of a fixed map to a toric threefold.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Rotation
import Canon.Lemmas.GromovWitten.FixedMaps.TorusField
import Canon.Lemmas.GromovWitten.ToricSpace.FixedPoints
import Canon.Lemmas.GromovWitten.ToricSpace.MapDifferential

/-!
# The torus field on the domain of a fixed map

Let `f` be a map of a curve to the toric threefold of a triangulation which is `z ↦ z ^ d` over the
invariant curves of interior sides on some spheres, and maps the rest of the curve to fixed points.
Then the field of the torus lifts to the curve: it turns the spheres with the weights `w / d`, where
`w` is the weight of the tangent line of the invariant curve, and is zero elsewhere.

## Main result

* `GromovWitten.ToricTriangulation.IsTorusField.of_isRotation`
-/

open Filter Function Set Topology RiemannSurface Canon.Models.RiemannSphereOnePoint
  GromovWitten.FixedMaps
open scoped Manifold OnePoint

noncomputable section

namespace GromovWitten.ToricTriangulation

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable {X : ToricTriangulation} {Y κ ι : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [RiemannSurface Y] {node : κ → Y × Y} {f : Y → X.ComplexPoints} {S : Set Y} {u : Fin 3 → ℂ}
  {ξ : atlas ℂ Y → ℂ → ℂ} {j : ι → OnePoint ℂ → Y} {r : ι → ℂ}

/-- The fixed point of a triangle lies in no other chart. -/
theorem fixedPoint_mem_source {σ τ : Fin X.numTriangles} :
    X.fixedPoint τ ∈ (chart σ).source ↔ τ = σ := by
  rw [chart_source, fixedPoint_mem_piece]
  refine ⟨fun h => X.range_injective (eq_of_subset_of_ncard_le h ?_ (toFinite _)),
    by rintro rfl; rfl⟩
  simp only [← image_univ, ncard_image_of_injective _ (X.vertex_injective _), le_refl]

/-- The field that turns the covers of invariant curves **lifts the field of the torus**. -/
theorem IsTorusField.of_isRotation (hξ : IsRotation S j r ξ) (hS : branches node ⊆ S)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f) {e : ι → X.InteriorSide} {d : ι → ℕ}
    (hj : ∀ k (z : OnePoint ℂ), f (j k z) = (e k).line (z.map (· ^ d k)))
    (hr : ∀ k, d k * r k = X.torusWeight u (e k).source.1 (e k).source.2)
    (h0 : ∀ y, (∀ k, y ∉ range (j k)) → f y ∈ range X.fixedPoint) : IsTorusField node f u ξ where
  mem_vectorFields := hξ.mem.1
  eq_zero e z hz hn := apply_eq_zero_of_mem hξ.mem e hz (hS hn)
  fieldDerivative_eq σ i y hy := by
    by_cases hyj : ∀ k, y ∉ range (j k)
    · obtain ⟨τ, hτ⟩ := h0 y hyj
      obtain rfl := fixedPoint_mem_source.1 (hτ ▸ hy)
      have h1 := hξ.eq_zero ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩ (chartAt ℂ y y) (by
        rwa [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)])
      rw [fieldDerivative, h1, zero_mul, ← hτ, fixedPoint, chart_chartMap, Pi.zero_apply, mul_zero]
    push Not at hyj
    obtain ⟨k, z, rfl⟩ := hyj
    -- the field in the chart of the first triangle
    have h0 (z : ℂ) : f (j k z) ∈ (chart (e k).source.1).source := by
      rw [hj, chart_source, ← range_chartMap]
      exact mem_range_self _
    have h1 (z : ℂ) (l : Fin 3) : fieldDerivative ξ (fun y => chart (e k).source.1 (f y) l)
        (j k z) = X.torusWeight u (e k).source.1 (l + 1) * chart (e k).source.1 (f (j k z)) l := by
      have h2 (w : ℂ) : chart (e k).source.1 (f (j k w)) =
          Pi.single ((e k).source.2 + 2) (w ^ d k) := by
        rw [hj]
        exact chart_chartMap _ _
      rw [← fieldDerivative_tensorMap (hξ.mdifferentiable k) (hξ.isOpenEmbedding k) hξ.mem.1
        (mdifferentiableAt_chart_comp hf (h0 z) l), hξ.tensorMap_eq, fieldDerivative_coe,
        sphereField_zero]
      simp only [Function.comp_apply, h2]
      obtain rfl | hl := eq_or_ne l ((e k).source.2 + 2)
      · simp only [Pi.single_eq_same, deriv_pow_field]
        rw [(by decide : ∀ i : Fin 3, i + 2 + 1 = i) _, ← hr k]
        obtain h | h := (d k).eq_zero_or_pos
        · simp [h]
        · linear_combination (d k * r k) * mul_pow_sub_one h.ne' z
      · simp [hl]
    have h2 (z : ℂ) (hz : f (j k z) ∈ (chart σ).source) :
        fieldDerivative ξ (fun y => chart σ (f y) i) (j k z) =
          X.torusWeight u σ (i + 1) * chart σ (f (j k z)) i := by
      have h3 := fieldDerivative_chart hf ξ (h0 z) hz
      rw [funext (h1 z)] at h3
      exact congrFun (h3.trans (changeOfFrame_torusField u (h0 z) hz)) i
    induction z using OnePoint.rec with
    | coe z => exact h2 z hy
    | infty =>
      have h3 := eventually_mem_source hf.continuous hy
      have h4 : Tendsto (fun z : ℂ => j k z) (coclosedCompact ℂ) (𝓝 (j k ∞)) :=
        (hξ.mdifferentiable k).continuous.continuousAt.tendsto.comp OnePoint.tendsto_coe_infty
      refine tendsto_nhds_unique_of_eventuallyEq
        ((mdifferentiableAt_fieldDerivative hξ.mem.1 (h3.mono fun x hx =>
          mdifferentiableAt_chart_comp hf hx i)).continuousAt.tendsto.comp h4)
        (((mdifferentiableAt_chart_comp hf hy i).continuousAt.tendsto.comp h4).const_mul _)
        ((h4.eventually h3).mono fun z hz => h2 z hz)

end GromovWitten.ToricTriangulation
