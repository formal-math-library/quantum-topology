import Canon.Lemmas.Hyperbolic.SiteCells.Gluing
import Canon.Published3.Hyperbolic.QuotientGluing

/-!
# The triangulation of a quotient by the tetrahedra of a system of sites

A symmetric system of sites in the hyperboloid gives tetrahedra that the group of symmetries
permutes. With their neighbours and orientations they are an invariant triangulation, and the gluing
of their orbits in the proofs is the official gluing that this triangulation induces.

## Main definitions and results

* `Published3.Links.QuotientGluing.invariantTriangulation`
* `Published3.Links.QuotientGluing.gluing_eq_quotientGluing`
-/

open Hyperbolic.SiteCells Hyperbolic.SiteCells.Sites

namespace Published3.Links.QuotientGluing

variable {ι : Type*} {S : Sites ι} {G : Type*} [Group G] [MulAction G ι] [DecidableEq ι]
  (ρ : S.Action G) (C : S.Centres) (hC : ρ.IsEquivariant C)
  (hor : ∀ g, 0 < LinearMap.det (ρ.rep g))

/-- The tetrahedra of a system of sites with an orientation preserving action of a group, as an
invariant triangulation: the tetrahedron on the other side of a triangle is the neighbour, and the
sign is the orientation. -/
noncomputable def invariantTriangulation : InvariantTriangulation G where
  Tet := S.Tetrahedron
  mulAction := ρ.flagAction 3
  partner a := (Tetrahedron.neighbour C a.1 a.2, a.2)
  partner_partner a := Prod.ext (Tetrahedron.neighbour_neighbour C a.1 a.2) rfl
  partner_smul g a := Prod.ext (ρ.neighbour_smulFlag (C := C) g a.1 a.2) rfl
  sign T := if T.orientation C = 1 then 1 else -1
  sign_partner a := by
    rw [Tetrahedron.orientation_neighbour C (Tetrahedron.neighbour_ne C a.1 a.2)
      fun _ hj => Tetrahedron.neighbour_vertex C _ hj]
    rcases (a.1.volume_ne_zero C).lt_or_gt with hv | hv <;> simp [Tetrahedron.orientation, hv]
  sign_smul g T := by
    show (if Tetrahedron.orientation C (ρ.smulFlag g T) = 1 then _ else _) = _
    rw [ρ.orientation_smulFlag hC (hor g)]

/-- **The gluing of the orbits of tetrahedra** of the proofs is the official one. -/
theorem gluing_eq_quotientGluing :
    ρ.gluing C hC hor = (invariantTriangulation ρ C hC hor).quotientGluing ρ.orbitEquiv := by
  have h : ρ.pairing C = (invariantTriangulation ρ C hC hor).quotientPartner := by
    funext ⟨q, i⟩
    obtain ⟨T, rfl⟩ : ∃ T, ρ.tetrahedronOrbit T = q := ⟨_, ρ.tetrahedronOrbit_orbitRep q⟩
    exact ρ.pairing_tetrahedronOrbit T i
  simp only [Action.gluing, InvariantTriangulation.quotientGluing, h]
  rfl

end Published3.Links.QuotientGluing
