/-
Unions of components of a gluing of tetrahedra in the two parts of the library.
-/
import Canon.Lemmas.Links2.Proofs.GluedTriangulation.PartiallyIdeal
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.Components
import Canon.Published2.GluingComponents

/-!
# Parts of a gluing of tetrahedra

A set of tetrahedra that the face gluings respect carries a gluing of its own, in the proofs
`Canon.TetrahedralGluing.restrict` and officially `Published2.GluingComponents.restrict`.

## Main results

* `Published2.Links.GluedTriangulation.pairing_restrict`: the two parts of a gluing agree.
* `Published2.Links.GluedTriangulation.restrict_eq_pairing`: every official part is one of the
  proofs.
-/

namespace Published2.Links.GluedTriangulation

variable (G : Canon.TetrahedralGluing)

/-- **Parts of a gluing agree**: for every set of tetrahedra that the face gluings respect, the part
of the gluing in the proofs has the official face pairing of the part. -/
theorem pairing_restrict (p : G.Tetrahedron → Prop) (hp : ∀ f, p (G.partner f).1 ↔ p f.1) :
    pairing (G.restrict p hp) =
      GluingComponents.restrict (pairing G) {t | p t} fun f => (hp f).2 := rfl

/-- Every official part of a gluing is one of the proofs: a set of tetrahedra that no face gluing
leaves is respected by the face gluings. -/
theorem restrict_eq_pairing (S : Set G.Tetrahedron) (hS : ∀ f, f.1 ∈ S → (G.partner f).1 ∈ S) :
    GluingComponents.restrict (pairing G) S hS =
      pairing (G.restrict (· ∈ S) fun f =>
        ⟨fun h => by simpa only [G.partner_partner] using hS (G.partner f) h, hS f⟩) := rfl

end Published2.Links.GluedTriangulation
