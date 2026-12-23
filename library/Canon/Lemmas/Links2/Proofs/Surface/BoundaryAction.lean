/-
The action of mapping classes on the fundamental group at a boundary point, for diffeomorphisms and
for homeomorphisms.
-/
import Canon.HomologyCylinder.Surface
import Canon.Lemmas.HomologyCylinder.HoledTorusTwist
import Canon.Lemmas.HomologyCylinder.SurfaceTop
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.StableMappingClass.Bridge.BoundaryAction

/-!
# The action of mapping classes on the fundamental group at the boundary

`StableMappingClass.boundaryAction` lets the mapping classes of diffeomorphisms of an oriented
smooth manifold act on the fundamental group at a boundary point, and the official
`Surface.OneBoundary.piMap` does so for the mapping classes of homeomorphisms of a surface with one
boundary circle.  On such a surface, with any smooth structure and orientation, the two agree: the
first is the second applied to the class of a diffeomorphism as a homeomorphism.

## Main definitions

* `Published2.Links.Surface.toMappingClassGroup`: the mapping class of a diffeomorphism, as that of
  a homeomorphism.

## Main results

* `Published2.Links.Surface.piMap_toMappingClassGroup`: the two actions agree.
-/

open scoped Manifold ContDiff
open Set AlgebraicTopology TopManifold

noncomputable section

namespace Published2.Links.Surface

variable {g : ℕ} (T : Surface.OneBoundary g) [ChartedSpace (EuclideanHalfSpace 2) T.carrier]

/-- The boundary of the surface in the smooth sense is its boundary circle. -/
theorem boundary_eq : (𝓡∂ 2).boundary T.carrier = T.boundary :=
  TopManifold.boundary_eq_modelBoundary.symm

/-- The base point lies on the boundary in the smooth sense. -/
theorem basepoint_mem_boundary : T.basepoint ∈ (𝓡∂ 2).boundary T.carrier := by
  rw [boundary_eq]
  exact T.basepoint_mem

variable [IsManifold (𝓡∂ 2) ∞ T.carrier] (o : Manifold.Orientation (𝓡∂ 2) T.carrier)

/-- A diffeomorphism that fixes the boundary is one of the homeomorphisms of the surface. -/
theorem diffeoGroup_le_homeoGroup :
    Surface.diffeoGroup o (∅ : Set T.carrier) ≤ T.homeoGroup := by
  intro f hf
  have h : f ∈ Homeomorph.fixing T.boundary := by
    rw [← boundary_eq]
    exact hf.1.2
  exact ⟨h, relativeHomology.map_apply_eq_self_of_eqOn
    ((subsingleton_homology_univ_iff 2).2 T.subsingleton_homology_two) _ _
    (fun x hx => h x hx) T.fundamentalClass⟩

/-- The mapping class of a diffeomorphism that fixes the boundary, as the mapping class of a
homeomorphism. -/
def toMappingClassGroup : Surface.Mod o (∅ : Set T.carrier) →* T.MappingClassGroup :=
  QuotientGroup.map _ _ (Subgroup.inclusion (diffeoGroup_le_homeoGroup T o)) fun f hf => by
    obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1
      (Surface.SmoothIsotopicThrough.isotopicThrough hf)
    refine Homeomorph.isotopicThrough_iff.2 ⟨F, h0, h1, fun t => ?_⟩
    obtain ⟨k, hk, hkF⟩ := hF t
    exact ⟨k, diffeoGroup_le_homeoGroup T o hk, hkF⟩

/-- **Mapping classes acting on the fundamental group at the boundary.**  On an official surface
with one boundary circle, with any smooth structure and orientation, the mapping class of a
diffeomorphism acts on the fundamental group at the base point as the class of the same
homeomorphism acts officially. -/
theorem piMap_toMappingClassGroup (φ : Surface.Mod o (∅ : Set T.carrier)) :
    (T.piMap (toMappingClassGroup T o φ) : MulAut (FundamentalGroup T.carrier T.basepoint)) =
      StableMappingClass.boundaryAction (basepoint_mem_boundary T) φ := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  exact MulEquiv.ext fun _ => rfl

end Published2.Links.Surface

end
