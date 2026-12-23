/-
The boundary torus of the solid torus, its longitude and its meridian, in the proofs.
-/
import Canon.Lemmas.Port.Notions.Manifold.SolidTorus
import Canon.Other.Proofs.Manifold.SolidTorus
import Canon.Published2.SolidTorus.Boundary

/-!
# The boundary of the solid torus

The proofs take the longitude and the meridian of the solid torus through the base points as subsets
of the boundary torus.  They are the images of the longitude and of the meridian as closed curves.

## Main results

* `Published2.Links.SolidTori.boundaryMap_eq`
* `Published2.Links.SolidTori.longitude_eq`
* `Published2.Links.SolidTori.meridian_eq`, `Published2.Links.SolidTori.port_meridian_eq`
-/

namespace Published2.Links.SolidTori

/-- The inclusion of the boundary torus into the solid torus used in the proofs is the official
one. -/
theorem boundaryMap_eq : Canon.SolidTorus.boundaryMap = Published2.SolidTorus.boundaryMap :=
  rfl

/-- The longitude used in the proofs is the set of points of the official longitude through the base
point of the boundary of the disc. -/
theorem longitude_eq :
    Canon.SolidTorus.longitude = Set.range (Published2.SolidTorus.longitude 1) := by
  ext p
  exact ⟨fun h => ⟨p.1, Prod.ext rfl (Eq.symm h)⟩, fun ⟨_, h⟩ => h ▸ rfl⟩

/-- The meridian used in the proofs is the set of points of the official meridian over the base
point of the circle. -/
theorem meridian_eq :
    Canon.SolidTorus.meridian = Set.range (Published2.SolidTorus.meridian 1) := by
  ext p
  exact ⟨fun h => ⟨p.2, Prod.ext (Eq.symm h) rfl⟩, fun ⟨_, h⟩ => h ▸ rfl⟩

/-- The second copy of the meridian in the proofs is the set of points of the official meridian over
the base point of the circle, too. -/
theorem port_meridian_eq :
    Port.SolidTorus.meridian = Set.range (Published2.SolidTorus.meridian 1) := by
  ext p
  exact ⟨fun h => ⟨p.2, Prod.ext (Eq.symm h) rfl⟩, fun ⟨_, h⟩ => h ▸ rfl⟩

end Published2.Links.SolidTori
