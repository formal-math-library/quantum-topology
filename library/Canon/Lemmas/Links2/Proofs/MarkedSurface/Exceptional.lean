/-
Exceptional components of marked surfaces: the notion used in the proofs and the official one.
-/
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Stuck
import Canon.Published2.ExceptionalSurface

/-!
# Exceptional components

A marked surface with an exceptional component, a sphere or a disc with few marked points, has no
ideal triangulation.  The proofs ask that a spherical component lies in the interior of the surface.
By invariance of the boundary this always holds, so the notion is the official one.

## Main results

* `Published2.Links.MarkedSurface.connectedComponent_subset_interior`: a component homeomorphic to
  the sphere has no boundary.
* `Published2.Links.MarkedSurface.hasExceptionalComponent_iff`: the two notions agree.
-/

open Set
open scoped Manifold

namespace Published2.Links.MarkedSurface

/-- A component of a marked surface that is homeomorphic to the sphere lies in the interior. -/
theorem connectedComponent_subset_interior {S : Canon.MarkedSurface} {x : S.carrier}
    (e : connectedComponent x ≃ₜ Canon.TwoSphere) : connectedComponent x ⊆ S.interior := by
  intro y hy
  have : LocallyConnectedSpace S.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S.carrier
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : Nonempty (connectedComponent x) := ⟨⟨y, hy⟩⟩
  have hs : (⟨y, hy⟩ : connectedComponent x) ∈ Canon.manifoldInterior 2 (connectedComponent x) := by
    rw [Canon.OpenPartialHomeomorph.mem_manifoldInterior_iff e.toOpenPartialHomeomorph (mem_univ _),
      Canon.manifoldInterior_eq_univ_of_chartedSpace]
    trivial
  rw [Canon.OpenPartialHomeomorph.mem_manifoldInterior_iff
    (isOpen_connectedComponent.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)
    (mem_univ _)] at hs
  have hb : y ∉ (𝓡∂ 2).boundary S.carrier := by
    rw [← Canon.manifoldBoundary_eq_boundary]
    exact fun h => h hs
  rwa [← ModelWithCorners.compl_interior, notMem_compl_iff] at hb

/-- **Exceptional components.**  A marked surface has an exceptional component in the sense of the
proofs exactly when it has one in the official sense. -/
theorem hasExceptionalComponent_iff (S : Canon.MarkedSurface) :
    S.HasExceptionalComponent ↔
      Published2.ExceptionalSurface.HasExceptionalComponent (𝓡∂ 2) S.marked := by
  refine exists_congr fun x => ⟨?_, ?_⟩
  · rintro (⟨e, -, h⟩ | ⟨e, hb, h⟩)
    exacts [⟨h, .inl e⟩, ⟨h, .inr ⟨e, hb⟩⟩]
  · rintro ⟨h, e | ⟨e, hb⟩⟩
    exacts [.inl ⟨e, e.elim connectedComponent_subset_interior, h⟩, .inr ⟨e, hb, h⟩]

end Published2.Links.MarkedSurface
