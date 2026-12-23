import Canon.Lemmas.Surface.IdealRealization.GroupCover
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Published2.Voltage.DerivedSurface

/-!
# Covers of a glued surface with a group of covering transformations

Let a surface be glued from ideal triangles, and let an element of a group be attached to every side
of every triangle.  The proofs glue a covering surface from one copy of each triangle for every
element of the group.  It is the official derived surface of this voltage assignment; only the order
of the triangle and the sheet in the names of the copies is the other one.

## Main results

* `groupSide_eq_swap`: the two gluing patterns.
* `groupProj_eq_proj`: the two projections.
-/

open Surface Published2.Voltage

namespace Published2.Links.Voltage

variable {F E G : Type*} [Group G] (side : F → Fin 3 → E) (c : F → Fin 3 → G)

/-- **The gluing pattern of the copies is the official derived one** of the ordinary voltage
assignment `c`, for every labelling of the sides and every group. -/
theorem groupSide_eq_swap (p : G × F) (k : Fin 3) :
    IdealRealization.groupSide side c p k = (derivedSide side (ofGroup c) p.swap k).swap :=
  rfl

/-- The covering surface of the proofs is the official derived surface: each copy of a triangle goes
to the copy in the same sheet by the identity. -/
def coverHomeomorph :
    IdealRealization (IdealRealization.groupSide side c) ≃ₜ DerivedSurface side (ofGroup c) :=
  IdealRealization.mapHomeomorph (Equiv.prodComm G F) (Equiv.prodComm G E) fun _ _ => rfl

/-- **The projection of the covering surface is the official one.** -/
theorem groupProj_eq_proj (x : IdealRealization (IdealRealization.groupSide side c)) :
    IdealRealization.groupProj side c x = proj side (ofGroup c) (coverHomeomorph side c x) := by
  obtain ⟨p, x, rfl⟩ := IdealRealization.exists_rep x
  rfl

end Published2.Links.Voltage
