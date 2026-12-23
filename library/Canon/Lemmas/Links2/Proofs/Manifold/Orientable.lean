/-
Orientable manifolds of the proofs and of the library.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.NormalSurfaces.TorusFamily.OrientableInterior
import Canon.Lemmas.Port.Notions.Manifold.TopologicalOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold

/-!
# Orientable manifolds of the proofs and the official ones

`Port.IsOrientableManifold n M` and its copy `Canon.IsOrientableManifold n M` ask for an atlas of
the interior of `M` whose changes of charts have local degree one. For a `C¹` manifold with boundary
this is `Manifold.IsOrientableB`, the orientability of the tangent bundle, in every dimension
`n ≥ 1`. For a topological manifold of dimension `n ≥ 2` it is the existence of an orientation in
local homology, `TopManifold.Orientation n M`.

## Main statements

* `Published2.Links.Manifold.portIsOrientableManifold_iff_isOrientableB`: `C¹` manifolds.
* `Published2.Links.Manifold.portIsOrientableManifold_iff_orientation`: topological manifolds.
-/

open Set Topology TopologicalSpace
open scoped Manifold

namespace Published2.Links.Manifold

variable {n : ℕ} [NeZero n]

/-- The two copies of the notion of the proofs agree. -/
theorem portIsOrientableManifold_iff {M : Type*} [TopologicalSpace M] :
    Port.IsOrientableManifold n M ↔ Canon.IsOrientableManifold n M :=
  and_congr_left fun _ => ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

variable {M : Type} [TopologicalSpace M]

/-- A `C¹` manifold with boundary that is an orientable topological manifold in the sense of the
proofs is orientable: its interior is, by local homology, and the orientation of the tangent spaces
extends to the boundary. -/
theorem isOrientableB_of_isOrientableManifold [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) 1 M]
    (h : Canon.IsOrientableManifold n M) : Manifold.IsOrientableB (𝓡∂ n) M := by
  let U : Opens M := ⟨Canon.manifoldInterior n M, Canon.isOpen_manifoldInterior⟩
  have hU : ∀ z : M, (𝓡∂ n).IsInteriorPoint z ↔ z ∈ U := fun z => by
    show z ∈ (𝓡∂ n).interior M ↔ z ∈ Canon.manifoldInterior n M
    rw [TopManifold.other_manifoldInterior_eq_modelInterior]
  refine NormalSurfaces.TorusFamily.isOrientableB_of_forall_isInteriorPoint_mem
    (fun z => (hU z).1) ?_
  rcases isEmpty_or_nonempty U with hE | hN
  · exact ⟨⟨fun x => hE.elim x, fun x => hE.elim x⟩⟩
  have : BoundarylessManifold (𝓡∂ n) U := ⟨fun z => by
    obtain ⟨e, he⟩ :=
      (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph (𝓡∂ n) (z : M)).1 ((hU z).2 z.2)
    exact (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph _ z).2
      ⟨(U.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans e,
        mem_univ _, he⟩⟩
  rw [Manifold.isOrientableB_iff_nonempty_orientation, finrank_euclideanSpace_fin]
  exact Export.nonempty_orientation_of_isOrientableManifold
    (h.of_isOpenEmbedding U.isOpen.isOpenEmbedding_subtypeVal)

/-- A `C¹` manifold with boundary, of any dimension `n ≥ 1`, is orientable in the sense of the
proofs, by an atlas of the interior of local degree one, exactly when it is orientable in the
official sense, by orientations of its tangent spaces. -/
theorem portIsOrientableManifold_iff_isOrientableB [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) 1 M] :
    Port.IsOrientableManifold n M ↔ Manifold.IsOrientableB (𝓡∂ n) M :=
  portIsOrientableManifold_iff.trans ⟨isOrientableB_of_isOrientableManifold,
    Bridge.isOrientableManifold_of_isOrientableB_halfSpace⟩

/-- From dimension two on, a topological space is an orientable manifold in the sense of the proofs
exactly when it is a topological manifold, with or without boundary, that has an official
orientation in local homology. -/
theorem portIsOrientableManifold_iff_orientation (hn : 2 ≤ n) :
    Port.IsOrientableManifold n M ↔
      TopManifold.IsTopologicalManifold n M ∧ Nonempty (TopManifold.Orientation n M) :=
  portIsOrientableManifold_iff.trans (Export.isOrientableManifold_iff_orientation hn)

end Published2.Links.Manifold
