/-
Closed orientable surfaces of the proofs and of the library.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Lemmas.Links2.Proofs.ThreeManifold.TwoSided
import Canon.Other.Proofs.Manifold.SurfaceClass
import Canon.Published2.ThreeManifold.ClosedSurface

/-!
# Closed orientable surfaces in 3-manifolds

The proofs about embedded surfaces ask for a closed surface with an atlas of orientation preserving
changes of charts and with an open bicollar. The official notion asks for an orientation and for a
closed product neighbourhood. The two agree for every subset of every space.

## Main statement

* `Published2.Links.ThreeManifold.isClosedOrientableSurfaceIn_iff`.
-/

namespace Published2.Links.ThreeManifold

/-- **Closed orientable surfaces.** A subset of a space is a closed orientable two-sided surface in
the sense of the proofs exactly when it is one in the official sense. -/
theorem isClosedOrientableSurfaceIn_iff {M : Type} [TopologicalSpace M] {S : Set M} :
    Canon.IsClosedOrientableSurfaceIn S ↔
      Published2.ThreeManifold.IsClosedOrientableSurface S := by
  have key (h : TopManifold.IsClosedManifold 2 S) :
      Canon.IsTwoSided S ↔ Manifold3.IsTwoSided S :=
    have := h.compactSpace
    have := h.t2Space
    isTwoSided_iff_of_paracompactSpace
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have h := TopManifold.isClosedManifold_iff_other.2 h₁
    exact ⟨h, ((Export.isOrientableManifold_iff_orientation le_rfl).1 h₂).2, (key h).1 h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨TopManifold.isClosedManifold_iff_other.1 h₁,
      (Export.isOrientableManifold_iff_orientation le_rfl).2
        ⟨(TopManifold.isClosedManifold_iff_isTopologicalManifold.1 h₁).1, h₂⟩, (key h₁).2 h₃⟩

end Published2.Links.ThreeManifold
