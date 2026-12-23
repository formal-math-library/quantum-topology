/-
The mirror image of a slice knot.
-/
import Canon.Knot.SliceKnot
import Canon.Knot.SphereMirror
import Canon.Lemmas.Knot.SliceIsotopy
import Canon.Lemmas.Knot.SphereRotation

/-!
# Linear isometries keep sliceness

A linear isometry of `ℝ⁴` keeps the ball and carries the slice surfaces of a knot of the
three-sphere to those of its image.

* `Knot.IsSlice.rotate`: the image of a slice knot under a linear isometry is slice.
* `Knot.isSlice_sphereMirror_iff`: a knot is slice exactly when its mirror image is.
-/

open scoped Manifold ContDiff

namespace Knot

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The slice genus of a knot is that of its image under a linear isometry of `ℝ⁴`. -/
theorem sliceGenus_rotate (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    sliceGenus (K.rotate A) = sliceGenus K := by
  have key : ∀ (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (g : ℕ),
      (∃ S, IsSliceSurface K S g) → ∃ S, IsSliceSurface (K.rotate A) S g := by
    rintro K A g ⟨S, hS⟩
    refine ⟨A '' S, hS.image_of_norm_eq A.contDiff A.symm.contDiff A.symm_apply_apply
      A.apply_symm_apply A.norm_map ?_⟩
    rw [Link.carrier_rotate, Set.image_image, Set.image_image]
    rfl
  unfold sliceGenus
  congr 1
  ext g
  refine ⟨fun h => ?_, key K A g⟩
  simpa using key (K.rotate A) A.symm g h

/-- The image of a slice knot under a linear isometry of `ℝ⁴` is slice. -/
theorem IsSlice.rotate (h : IsSlice K)
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) : IsSlice (K.rotate A) :=
  (sliceGenus_rotate A).trans h

/-- A knot is slice exactly when its mirror image is. -/
theorem isSlice_sphereMirror_iff : IsSlice K.sphereMirror ↔ IsSlice K :=
  ⟨fun h => (sliceGenus_rotate sphereMirrorMap).symm.trans h, fun h => h.rotate sphereMirrorMap⟩

end Knot
