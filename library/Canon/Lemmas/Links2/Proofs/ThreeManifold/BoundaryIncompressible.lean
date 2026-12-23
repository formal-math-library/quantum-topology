/-
Boundary-incompressible surfaces of the proofs and of the library.
-/
import Canon.Bridge.Proofs.Manifold3.BoundaryIncompressible
import Canon.Bridge.Proofs.Surface.Submanifold

/-!
# Boundary incompressibility of the proofs and the official one

In a topological 3-manifold `Canon.IsBoundaryIncompressible S` says that `S` is a proper surface
and `Manifold3.IsBoundaryIncompressible S`.

## Main statements

* `Published2.Links.ThreeManifold.isProperlyEmbeddedSurface_iff`: properly embedded surfaces.
* `Published2.Links.ThreeManifold.isBoundaryIncompressible_iff`: boundary incompressibility.
-/

namespace Published2.Links.ThreeManifold

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- In a topological 3-manifold the properly embedded surfaces of the proofs are exactly the proper
submanifolds of dimension two. -/
theorem isProperlyEmbeddedSurface_iff (hM : TopManifold.IsTopologicalManifold 3 M) :
    Canon.IsProperlyEmbeddedSurface S ↔ TopManifold.IsProperSubmanifold 3 2 S := by
  have := hM.t2Space
  have := hM.secondCountableTopology
  exact ⟨fun h => h.isProperSubmanifold, fun h =>
    Canon.isProperlyEmbeddedSurface_of_charts h.2.1 fun p hp => h.exists_middleLevelChart hp⟩

/-- In a topological 3-manifold the boundary incompressible surfaces of the proofs are exactly the
proper surfaces that are boundary incompressible in the official sense: it makes no difference
whether the end points of an arc slide in the boundary or stay fixed. -/
theorem isBoundaryIncompressible_iff (hM : TopManifold.IsTopologicalManifold 3 M) :
    Canon.IsBoundaryIncompressible S ↔
      TopManifold.IsProperSubmanifold 3 2 S ∧ Manifold3.IsBoundaryIncompressible S :=
  ⟨fun h => ⟨h.properlyEmbedded.isProperSubmanifold, h.toManifold3 hM⟩,
    fun h => h.2.toOther hM ((isProperlyEmbeddedSurface_iff hM).2 h.1)⟩

end Published2.Links.ThreeManifold
