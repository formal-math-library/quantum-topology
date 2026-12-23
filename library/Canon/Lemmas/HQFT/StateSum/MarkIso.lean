/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Filling

/-!
# Isomorphisms of marks

An isomorphism of marks over an X-homeomorphism renames the vertices, keeping the order on every
edge, and carries the triangulation and, up to homotopy, the paths of one mark to those of the
other.  Isomorphic marks have the same degrees and colourings.
-/

open PreAbstractSimplicialComplex
open scoped Manifold

universe u v'

noncomputable section

namespace HQFT.StateSum

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- An isomorphism of marks over an X-homeomorphism `f`. -/
structure Mark.Iso {M N : XManifold.{u} X x 2} (f : M.XHomeomorph N) (m : Mark x M)
    (m' : Mark x N) where
  /-- The renaming of the vertices. -/
  e : Fin m.T.numVertices ≃ Fin m'.T.numVertices
  lt : ∀ u v, u < v → {u, v} ∈ m.T.faces → e u < e v
  mem_iff : ∀ s : Finset (Fin m.T.numVertices), s.image e ∈ m'.T.faces ↔ s ∈ m.T.faces
  apply : ∀ (y : m.T.complex.stdRealization) (y' : m'.T.complex.stdRealization),
    (∀ v, (y' : Fin m'.T.numVertices → ℝ) (e v) = (y : Fin m.T.numVertices → ℝ) v) →
      m'.T.toHomeomorph y' = f.toDiffeomorph (m.T.toHomeomorph y)
  path : ∀ v, ∃ h : M.charMap (m.T.vertex v) = N.charMap (m'.T.vertex (e v)),
    ((m'.path (e v)).cast h rfl).Homotopic (m.path v)

end HQFT.StateSum

end
