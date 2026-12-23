/-
Restrictions of holomorphic maps of surfaces with boundary to open sets.
-/
import Canon.Geometry.Manifold.RiemannSurface.Bordered

/-!
# Restrictions of holomorphic maps to open sets

## Main result

* `SkeinCount.isHolomorphic_comp_coe`: the restriction of a holomorphic map is holomorphic.
-/

open Set TopologicalSpace BorderedRiemannSurface
open scoped Manifold

noncomputable section

namespace SkeinCount

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The points of a chart of an open set. -/
theorem subtypeRestr_symm_coe {O : Opens S} (x : O) {v : EuclideanHalfSpace 2}
    (hv : v ∈ ((chartAt (EuclideanHalfSpace 2) (x : S)).subtypeRestr ⟨x⟩).target) :
    ((((chartAt (EuclideanHalfSpace 2) (x : S)).subtypeRestr ⟨x⟩).symm v : O) : S) =
      (chartAt (EuclideanHalfSpace 2) (x : S)).symm v :=
  (chartAt (EuclideanHalfSpace 2) (x : S)).subtypeRestr_symm_apply ⟨x⟩ hv

/-- The restriction of a holomorphic map to an open set is holomorphic. -/
theorem isHolomorphic_comp_coe {T : Type*} [TopologicalSpace T]
    [ChartedSpace (EuclideanHalfSpace 2) T] {f : S → T} (hf : IsHolomorphic f) (O : Opens S) :
    IsHolomorphic fun p : O => f p := by
  refine ⟨hf.1.comp continuous_subtype_val, fun e he e' he' => ?_⟩
  obtain ⟨x, hx⟩ := mem_iUnion.1 he
  obtain rfl := mem_singleton_iff.1 hx
  refine ((hf.2 _ (chart_mem_atlas _ (x : S)) e' he').mono fun z hz => ⟨hz.1,
    OpenPartialHomeomorph.subtypeRestr_target_subset _ _ hz.2.1, ?_⟩).congr fun z hz => ?_
  · have := hz.2.2
    rwa [mem_preimage, mem_preimage, subtypeRestr_symm_coe x hz.2.1] at this
  · simp only [Function.comp_apply, subtypeRestr_symm_coe x hz.2.1]

end SkeinCount
