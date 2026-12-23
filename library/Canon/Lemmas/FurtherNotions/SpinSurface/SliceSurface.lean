/-
Slice surfaces of knots are the surfaces in the ball bounded by one-component links.
-/
import Canon.Knot.Slice
import Canon.Lemmas.FurtherNotions.SpinSurface.Setting
import Canon.Lemmas.Surface.TypeCompact

/-!
# Slice surfaces and capping surfaces

A surface in the ball that caps off a sublink may have several components and need not be
orientable. For a knot, the connected orientable ones are the slice surfaces.

## Main results

* `FurtherNotions.SpinSurface.isSliceSurface_iff`: the slice surfaces of genus `g` of a knot are the
  surfaces in the ball bounded by the knot that are of genus `g` with one boundary circle.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace FurtherNotions.SpinSurface

/-- **The slice surfaces of genus `g` of a knot `K` are the surfaces in the ball bounded by `K`
that are connected and orientable of genus `g` with one boundary circle.** -/
theorem isSliceSurface_iff (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (S : Set (EuclideanSpace ℝ (Fin 4))) (g : ℕ) :
    Knot.IsSliceSurface K S g ↔ IsCappingSurface K Finset.univ S ∧ Surface.IsOfType S g 1 0 := by
  have hK : (Subtype.val '' K.carrier : Set (EuclideanSpace ℝ (Fin 4))) =
      ⋃ i ∈ (Finset.univ : Finset (Fin 1)), Set.range fun t =>
        (K i t : EuclideanSpace ℝ (Fin 4)) := by
    simp only [Knot.Link.carrier, Set.image_iUnion, ← Set.range_comp, Finset.mem_univ,
      Set.iUnion_true]
    rfl
  constructor
  · rintro ⟨h1, h2, h3⟩
    have := h3.compactSpace
    exact ⟨⟨isCompact_iff_compactSpace.2 this, h1, h2.trans hK⟩, h3⟩
  · rintro ⟨h, h3⟩
    exact ⟨h.exists_chart, h.inter_sphere.trans hK.symm, h3⟩

end FurtherNotions.SpinSurface
