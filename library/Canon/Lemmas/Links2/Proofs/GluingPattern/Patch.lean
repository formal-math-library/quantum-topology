import Canon.Lemmas.Topology.TetrahedralGluing.FaceStar
import Canon.Lemmas.Topology.TetrahedralGluing.FourMoves
import Canon.Published2.GluingPattern.Stellar

/-!
# Patches of gluings and gluing patterns

The proofs about moves of triangulations glue a patch of tetrahedra into its surroundings.  Both are
official gluing patterns: the surroundings are arbitrary ones, and the patches are those in which no
two boundary triangles are glued to each other.  The patches that the moves exchange are the
official ones.

## Main results

* `Published2.Links.GluingPattern.contextEquiv`: surroundings are gluing patterns.
* `Published2.Links.GluingPattern.patchEquiv`: patches are the gluing patterns in which every
  boundary triangle is glued to a tetrahedron.
* `Published2.Links.GluingPattern.twoBipyramid_eq`, `threeBipyramid_eq`, `faceStar_eq`,
  `coneTetrahedra_eq`: the patches of the moves.
-/

universe u v

open TetrahedralGluing

namespace Published2.Links.GluingPattern

variable {τ : Type u} {B : Type v}

/-- The surroundings of a patch, in the sense of the proofs, are the official gluing patterns: ports
are boundary triangles. -/
def contextEquiv : Context τ B ≃ Published2.GluingPattern τ B where
  toFun C := ⟨C.partner, C.map, C.partner_partner, C.partner_ne, C.map_self, C.map_partner⟩
  invFun G :=
    ⟨G.partner, G.vertexMap, G.partner_partner, G.partner_ne, G.vertexMap_apex, G.vertexMap_partner⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Patches, in the sense of the proofs, are the official gluing patterns in which every boundary
triangle is glued to a face of a tetrahedron. -/
def patchEquiv :
    Patch τ B ≃ {G : Published2.GluingPattern τ B // ∀ b, (G.partner (.inr b)).isLeft} where
  toFun P := ⟨contextEquiv P.toPairing, P.isLeft_port⟩
  invFun G := ⟨contextEquiv.symm G.1, G.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Gluing patterns are equal when their triangles are glued alike. -/
theorem ext {G G' : Published2.GluingPattern τ B} (h : ∀ f, G.partner f = G'.partner f)
    (h' : ∀ f, G.vertexMap f = G'.vertexMap f) : G = G' := by
  obtain ⟨p, m, _, _, _, _⟩ := G
  obtain ⟨p', m', _, _, _, _⟩ := G'
  obtain rfl : p = p' := funext h
  obtain rfl : m = m' := funext h'
  rfl

/-- The bipyramid of two tetrahedra is the official one. -/
theorem twoBipyramid_eq :
    (patchEquiv Patch.twoBipyramid).1 = Published2.GluingPattern.twoBipyramid :=
  ext (by decide +kernel) (by decide +kernel)

/-- The bipyramid of three tetrahedra around an edge is the official one. -/
theorem threeBipyramid_eq :
    (patchEquiv Patch.threeBipyramid).1 = Published2.GluingPattern.threeBipyramid :=
  ext (by decide +kernel) (by decide +kernel)

/-- The star of a point in the common face of two tetrahedra is the official one. -/
theorem faceStar_eq : (patchEquiv Patch.faceStar).1 = Published2.GluingPattern.faceStar :=
  ext (by decide +kernel) (by decide +kernel)

/-- The four tetrahedra around a point of a tetrahedron are the official ones. -/
theorem coneTetrahedra_eq :
    (patchEquiv Patch.coneTetrahedra).1 = Published2.GluingPattern.coneTetrahedra :=
  ext (by decide +kernel) (by decide +kernel)

end Published2.Links.GluingPattern
