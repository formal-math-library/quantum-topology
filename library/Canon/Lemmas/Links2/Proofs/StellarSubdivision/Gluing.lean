/-
Subdivisions of a gluing at its tetrahedra and faces.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.FaceSubdivision
import Canon.Published2.StellarSubdivision

/-!
# Subdivisions of a gluing at its tetrahedra and faces

The gluings that the proofs get from a gluing by putting a new vertex into each tetrahedron, and
then into each face, are the official subdivisions.

## Main statements

* `Published2.Links.StellarSubdivision.coneSubdivision_eq`: the subdivisions at the tetrahedra.
* `Published2.Links.StellarSubdivision.faceSubdivision_eq`: the subdivisions at the tetrahedra and
  the faces.
-/

open TetrahedralGluing

namespace Published2.Links.StellarSubdivision

variable {σ : Type} (K : TetrahedralGluing σ)

/-- **The subdivisions at all tetrahedra are equal**, for every gluing. -/
theorem coneSubdivision_eq :
    TetrahedralGluing.coneSubdivision K = Published2.StellarSubdivision.coneSubdivision K :=
  rfl

/-- **The subdivisions at all tetrahedra and all faces are equal**, for every gluing. -/
theorem faceSubdivision_eq :
    TetrahedralGluing.faceSubdivision K = Published2.StellarSubdivision.faceSubdivision K := by
  refine Patch.gluing_ext (fun f => ?_) fun f => rfl
  obtain ⟨⟨t, ⟨⟨a, b⟩, h⟩⟩, l⟩ := f
  have ha : K.vertexMap (t, a) a = (K.partner (t, a)).2 := K.vertexMap_self (t, a)
  simp [TetrahedralGluing.faceSubdivision, Published2.StellarSubdivision.faceSubdivision, ha]

end Published2.Links.StellarSubdivision
