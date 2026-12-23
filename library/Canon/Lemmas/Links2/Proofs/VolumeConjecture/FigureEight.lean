/-
The certified tetrahedra of the figure-eight knot and the official gluing.
-/
import Canon.Geometry.Hyperbolic.FigureEight
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.FigureEightGluing

/-!
# The certified tetrahedra of the figure-eight knot

The data `VolumeConjecture.Expansion.FourOne.gluingData` describe two ideal tetrahedra with their
vertices at infinity, the pairing of their faces and the matrices of the pairings. As tetrahedra
with glued faces they are the official `FigureEightKnot.gluing`, up to the names of the vertices.

## Main definition

* `Published2.Links.VolumeConjecture.facePairing`: the gluing of tetrahedra that certified data
  describe.

## Main statement

* `Published2.Links.VolumeConjecture.isIso_facePairing`: for the data of the figure-eight knot it is
  isomorphic to the official gluing.
-/

open VolumeConjecture.Expansion

namespace Published2.Links.VolumeConjecture

/-- The gluing of tetrahedra that the data `D` describe: the tetrahedron across each face and the
correspondence of the vertices are those of the data. -/
def facePairing {n : ℕ} (D : GluingData n) (h : D.IsValid) : TetrahedralGluing (Fin n) where
  partner f := (D.neighbour f.1 f.2, D.perm f.1 f.2 f.2)
  vertexMap f := D.perm f.1 f.2
  partner_partner f := by
    obtain ⟨h1, h2, -⟩ := of_decide_eq_true h.table f.1 f.2
    exact Prod.ext h1 (by simp [h2])
  partner_ne f hf := (of_decide_eq_true h.table f.1 f.2).2.2
    ⟨congrArg Prod.fst hf, congrArg Prod.snd hf⟩
  vertexMap_self _ := rfl
  vertexMap_partner f := (of_decide_eq_true h.table f.1 f.2).2.1

/-- **The gluings agree**: the two certified tetrahedra of the figure-eight knot are glued as in the
official gluing, after a change of the names of their vertices. -/
theorem isIso_facePairing :
    (facePairing FourOne.gluingData FourOne.gluingData_isValid).IsIso FigureEightKnot.gluing :=
  ⟨Equiv.refl _, ![⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩,
    ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩], by decide +kernel⟩

end Published2.Links.VolumeConjecture
