import Canon.Bridge.Proofs.FactorizationHomology.Smooth.PostMap
import Canon.Published2.SurfaceEmbeddings

/-!
# Planes embedded in a surface

The proofs on factorization homology use the space of the embeddings of `r` disjoint planes in an
oriented surface.  This is the official space of the embeddings of `r` disjoint copies of the plane,
and composition with an embedding of the surface in another one is the official map.
-/

universe u

open CategoryTheory FactorizationHomology FactorizationHomology.Bridge

noncomputable section

namespace Published2.Links.PlanesInto

variable {U M : Surface.{u} false} {r : ℕ}

/-- For every oriented surface `M` and every number `r` the space `PlanesInto M r` of the proofs is
the official space of the embeddings in `M` of `r` disjoint copies of the plane. -/
def homeomorph (M : Surface.{u} false) (r : ℕ) :
    PlanesInto M r ≃ₜ SurfaceEmbeddings (Fin r) (Surface.plane.{u} false) M :=
  Homeomorph.refl _

/-- The homeomorphism keeps each of the embedded planes. -/
theorem homeomorph_apply (g : PlanesInto M r) (i : Fin r) : homeomorph M r g i = g.1 i := rfl

/-- For every embedding `a` of oriented surfaces, `PlanesInto.postcomp` of the proofs is the
official map of spaces of embeddings that `a` induces: the composition of the embedded planes with
`a`. -/
theorem homeomorph_postcomp (g : PlanesInto U r) (a : U ⟶ M) :
    homeomorph M r (g.postcomp a) = SurfaceEmbeddings.pushforward a (homeomorph U r g) := rfl

end Published2.Links.PlanesInto
