/-
Boundary-parallel surfaces of the proofs and of the library.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Manifold3.InnermostDisc
import Canon.Bridge.Proofs.Surface.Submanifold
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.EmbeddedSurface
import Canon.Manifold3.BoundaryParallel

/-!
# Boundary-parallel surfaces of the proofs and the official ones

For compact proper surfaces of a topological 3-manifold `Canon.IsBoundaryParallel` and its copy
`Port.IsBoundaryParallel` agree with `Manifold3.IsBoundaryParallel`. For other proper surfaces they
also ask for a product region with closed image.

## Main statements

* `Published2.Links.ThreeManifold.isBoundaryParallel_iff`,
  `Published2.Links.ThreeManifold.portIsBoundaryParallel_iff`: agreement for compact surfaces.
* `Published2.Links.ThreeManifold.isBoundaryParallel_iff_exists_isClosedEmbedding`: all proper
  surfaces.
-/

open Set Topology
open scoped unitInterval

namespace Published2.Links.ThreeManifold

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A proper surface of a topological 3-manifold is boundary parallel in the sense of the proofs
exactly when it has a product region of the official notion whose image is closed. -/
theorem isBoundaryParallel_iff_exists_isClosedEmbedding
    (hM : TopManifold.IsTopologicalManifold 3 M) (hS : TopManifold.IsProperSubmanifold 3 2 S) :
    Canon.IsBoundaryParallel S ↔ ∃ h : S × I → M, IsClosedEmbedding h ∧ (∀ s : S, h (s, 0) = s) ∧
      (∀ s : S, h (s, 1) ∈ TopManifold.boundary 3 M) ∧
      ∀ s : S, (s : M) ∈ TopManifold.boundary 3 M → ∀ t, h (s, t) ∈ TopManifold.boundary 3 M := by
  have := hM.t2Space
  have := hM.secondCountableTopology
  have hS' : Canon.IsProperlyEmbeddedSurface S :=
    Canon.isProperlyEmbeddedSurface_of_charts hS.2.1 fun p hp => hS.exists_middleLevelChart hp
  simp only [Canon.IsBoundaryParallel, hM.boundary_eq_other, hS'.mem_boundary_iff]

/-- A compact proper surface of a topological 3-manifold is boundary parallel in the sense of the
proofs exactly when it is so in the official sense. -/
theorem isBoundaryParallel_iff (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (hK : IsCompact S) :
    Canon.IsBoundaryParallel S ↔ Manifold3.IsBoundaryParallel S := by
  have := hM.t2Space
  have := isCompact_iff_compactSpace.1 hK
  rw [isBoundaryParallel_iff_exists_isClosedEmbedding hM hS]
  exact exists_congr fun h => and_congr_left fun _ =>
    ⟨fun hh => hh.isEmbedding, fun hh => hh.continuous.isClosedEmbedding hh.injective⟩

/-- The same for the other copy of the notion of the proofs. -/
theorem portIsBoundaryParallel_iff (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (hK : IsCompact S) :
    Port.IsBoundaryParallel S ↔ Manifold3.IsBoundaryParallel S :=
  isBoundaryParallel_iff hM hS hK

end Published2.Links.ThreeManifold
