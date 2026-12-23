import Canon.Other.Proofs.Lemmas.Topology.SphereArcs.Painting
import Canon.Published2.PlaneTopology.ComplementaryDomain

/-!
# The regions of a painting of the sphere

The proofs paint the sphere outside some discs that are joined by arcs.  The regions of a painting
are the complementary domains of the union of its discs and arcs.
-/

namespace Published2.Links.Plane

open PlaneTopology

/-- A set is a region of a painting in the sense of the proofs exactly when it is an official
complementary domain of the union of the discs and the arcs of the painting. -/
theorem isRegion_iff {V E : Type} (P : Canon.Sphere2.Painting V E) (R : Set Canon.Sphere2) :
    P.IsRegion R ↔ IsComplementaryDomain P.net R :=
  Iff.rfl

end Published2.Links.Plane
