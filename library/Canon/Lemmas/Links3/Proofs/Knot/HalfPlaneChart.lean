/-
Charts of space that flatten a surface onto a half-plane are boundary slice charts.
-/
import Canon.Lemmas.Knot.SurfaceAtlas
import Canon.Published2.Submanifold.BoundarySliceChart

/-!
# Charts of space that flatten a surface onto a half-plane

The proofs about surfaces with boundary in `ℝ³` use diffeomorphisms between open sets of `ℝ³`,
defined at a given point of the surface, that carry the surface onto a closed half-plane. They are
the boundary slice charts around that point in which one coordinate vanishes on the surface.

## Main results

* `Published3.Links.existsUnique_halfPlaneChart_iff`: the comparison.
-/

open Published2.Submanifold
open scoped Manifold ContDiff

namespace Published3.Links

/-- A chart `φ` of `ℝ³` belongs to exactly one half-plane chart of the set `F` at its point `p` if
it is a boundary slice chart for `F` that is defined at `p`, with the first coordinate zero and the
second one not negative on `F`, and to none otherwise. -/
theorem existsUnique_halfPlaneChart_iff {F : Set (EuclideanSpace ℝ (Fin 3))} {p : F}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} :
    (∃! d : Knot.HalfPlaneChart F p, d.toFlat = φ) ↔
      IsBoundarySliceChart φ F 1 {0} ∧ (p : EuclideanSpace ℝ (Fin 3)) ∈ φ.source := by
  have hφ := IsManifold.mem_maximalAtlas_iff_contMDiffOn (I := 𝓡 3) (n := ∞) φ
  rw [contMDiffOn_iff_contDiffOn, contMDiffOn_iff_contDiffOn] at hφ
  constructor
  · rintro ⟨d, rfl, -⟩
    refine ⟨⟨hφ.2 ⟨d.contDiffOn, d.contDiffOn_symm⟩, by simp, fun x hx => ?_⟩, d.mem_source⟩
    refine (OpenPartialHomeomorph.IsImage.of_image_eq d.image_eq hx).symm.trans ?_
    simp [and_comm]
  · rintro ⟨h, h4⟩
    obtain ⟨h1, h2⟩ := hφ.1 h.mem_maximalAtlas
    refine ⟨⟨φ, h4, h1, h2, OpenPartialHomeomorph.IsImage.image_eq fun x hx => ?_⟩, rfl, ?_⟩
    · rw [h.mem_iff x hx]
      simp [and_comm]
    · rintro ⟨ψ, _, _, _, _⟩ rfl
      rfl

end Published3.Links
