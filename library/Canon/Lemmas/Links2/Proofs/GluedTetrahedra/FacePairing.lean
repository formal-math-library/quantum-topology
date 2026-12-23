/-
The pairing of the sides of a triangulation in the proofs and the official face pairing.
-/
import Canon.Lemmas.SpineCalculus.Derived.PairedGluing
import Canon.Published2.FacePairing

/-!
# The face pairing of a triangulation

The proofs about triangulations by glued tetrahedra use the side glued to a side, the map of the
vertices that glues the two, and the two together as a gluing of tetrahedra. They are the parts of
the official face pairing `Published2.FacePairing.facePairing`.

## Main results

* `Published2.Links.FacePairing.otherSide_eq`: the side glued to a side is its official partner.
* `Published2.Links.FacePairing.sideGluing_eq`: the map of the vertices is the official one.
* `Published2.Links.FacePairing.pairedGluing_eq`: the gluings of tetrahedra are equal.
-/

open TuraevViro SpineCalculus

namespace Published2.Links.FacePairing

open Published2.FacePairing (facePairing)

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- **The side glued to a side** in the proofs is its partner in the official face pairing. -/
theorem otherSide_eq (s : T.Tet × Fin 4) : otherSide T s = (facePairing T).partner s :=
  rfl

/-- **The map of the vertices** from a side to its partner is that of the official face pairing. -/
theorem sideGluing_eq (s : T.Tet × Fin 4) : sideGluing T s = (facePairing T).vertexMap s :=
  Bool.cond_eq_ite ..

/-- **The gluing of tetrahedra of the proofs is the official face pairing.** -/
theorem pairedGluing_eq : pairedGluing T = facePairing T := by
  have h : sideGluing T = (facePairing T).vertexMap := funext (sideGluing_eq T)
  simp only [pairedGluing, h]
  rfl

end Published2.Links.FacePairing
