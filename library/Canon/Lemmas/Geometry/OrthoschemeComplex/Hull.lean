/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Metric.OrthoschemeComplex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finsupp.Order
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# The points of a realised complex

The points of a realised complex, given by barycentric coordinates, are the union of the simplices
that the basis vectors of the faces span.

## Main result

* `Geometry.OrthoschemeComplex.Point.range_weight`: the barycentric coordinates of the points fill
  the convex hulls of the basis vectors of the faces.
-/

namespace Geometry.OrthoschemeComplex

variable {V : Type*}

/-- **The realisation as a union of simplices**: the barycentric coordinates of the points of `K`
fill the convex hulls of the basis vectors of its faces. -/
theorem Point.range_weight (K : AbstractSimplicialComplex V) (rank : V → ℤ) :
    Set.range (Point.weight : Point K rank → V →₀ ℝ) =
      ⋃ t ∈ K.faces, convexHull ℝ ((Finsupp.single · 1) '' (t : Set V)) := by
  refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun t ht w hw => ?_)
  · rintro _ ⟨p, rfl⟩
    have h := (convex_convexHull ℝ _).sum_mem (fun v _ => p.weight_nonneg v) p.sum_weight
      fun v hv => subset_convexHull ℝ _ (Set.mem_image_of_mem (Finsupp.single · (1 : ℝ)) hv)
    simp only [Finsupp.smul_single_one] at h
    exact Set.mem_biUnion p.support_mem (p.weight.sum_single.subst h)
  · have h0 (v : V) : 0 ≤ w v :=
      convexHull_min (t := (Finsupp.lapply v : (V →₀ ℝ) →ₗ[ℝ] ℝ) ⁻¹' Set.Ici 0)
        (by rintro _ ⟨u, -, rfl⟩; exact Finsupp.single_nonneg.2 (zero_le_one (α := ℝ)) v)
        ((convex_Ici 0).linear_preimage _) hw
    have h1 : (w.sum fun _ r => r) = 1 := by
      have := convexHull_min (t := Finsupp.linearCombination ℝ (fun _ : V => (1 : ℝ)) ⁻¹' {1})
        (by rintro _ ⟨u, -, rfl⟩; simp) ((convex_singleton 1).linear_preimage _) hw
      simpa [Finsupp.linearCombination_apply] using this
    have h2 := convexHull_min (t := (Finsupp.supported ℝ ℝ (t : Set V) : Set (V →₀ ℝ)))
      (by rintro _ ⟨u, hu, rfl⟩; exact Finsupp.single_mem_supported ℝ 1 hu)
      (Finsupp.supported ℝ ℝ (t : Set V)).convex hw
    refine ⟨⟨w, h0, h1, (K.isRelLowerSet_faces ht).2 h2 ?_⟩, rfl⟩
    exact Finsupp.support_nonempty_iff.2 fun h => by simp [h] at h1

end Geometry.OrthoschemeComplex
