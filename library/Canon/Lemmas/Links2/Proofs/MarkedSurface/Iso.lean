/-
Isomorphisms of marked surfaces: the notion used in the proofs and the official one.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Manifold.Surface.Marked
import Canon.Published2.MarkedSurface.Iso

/-!
# Isomorphisms of marked surfaces

The proofs compare two marked surfaces by `Canon.MarkedSurface.Iso`: the orientation preserving
diffeomorphisms that carry the marked points of the first onto those of the second.  The official
`Published2.MarkedSurface.Iso` says the same of an orientation and a set of marked points, where
orientations are in the official form.  For marked surfaces both have the same elements, with the
same underlying diffeomorphism, the same identity, the same composites and the same inverses.

## Main results

* `Published2.Links.MarkedSurface.isoEquiv`: the two notions of isomorphism of marked surfaces have
  the same elements.
* `Published2.Links.MarkedSurface.isoEquiv_refl`, `Published2.Links.MarkedSurface.isoEquiv_trans`,
  `Published2.Links.MarkedSurface.isoEquiv_symm`: identities, composites and inverses agree.
-/

open Manifold.Orientation
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

/-- The isomorphisms between two marked surfaces in the sense of the proofs are the official
isomorphisms between them: the correspondence keeps the underlying diffeomorphism. -/
def isoEquiv (S T : Canon.MarkedSurface) :
    Canon.MarkedSurface.Iso S T ≃ Published2.MarkedSurface.Iso
      (ofOther S.orientation) (S.marked : Set S) (ofOther T.orientation) (T.marked : Set T) where
  toFun f := ⟨f.toDiffeomorph, (preserves_ofOther_iff _ _ _).2 f.isOrientationPreserving,
    f.image_marked⟩
  invFun f := ⟨f.toDiffeomorph, (preserves_ofOther_iff _ _ _).1 f.preserves, f.image_eq⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Corresponding isomorphisms of marked surfaces have the same underlying diffeomorphism. -/
@[simp] theorem isoEquiv_toDiffeomorph {S T : Canon.MarkedSurface}
    (f : Canon.MarkedSurface.Iso S T) : (isoEquiv S T f).toDiffeomorph = f.toDiffeomorph := rfl

/-- The identity of a marked surface in the sense of the proofs is the official one. -/
theorem isoEquiv_refl (S : Canon.MarkedSurface) :
    isoEquiv S S (Canon.MarkedSurface.Iso.refl S) = Published2.MarkedSurface.Iso.refl _ _ := rfl

/-- Composites of isomorphisms of marked surfaces in the sense of the proofs are the official
ones. -/
theorem isoEquiv_trans {S T U : Canon.MarkedSurface} (f : Canon.MarkedSurface.Iso S T)
    (g : Canon.MarkedSurface.Iso T U) :
    isoEquiv S U (f.trans g) = (isoEquiv S T f).trans (isoEquiv T U g) := rfl

/-- Inverses of isomorphisms of marked surfaces in the sense of the proofs are the official
ones. -/
theorem isoEquiv_symm {S T : Canon.MarkedSurface} (f : Canon.MarkedSurface.Iso S T) :
    isoEquiv T S f.symm = (isoEquiv S T f).symm := rfl

end Published2.Links.MarkedSurface
