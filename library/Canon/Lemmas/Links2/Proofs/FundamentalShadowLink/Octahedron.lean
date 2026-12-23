/-
The pieces of the complement of a fundamental shadow link as octahedra: the proofs and the official
notion.
-/
import Canon.Lemmas.Links2.Proofs.FundamentalShadowLink.Pieces
import Canon.Lemmas.Links2.TruncatedOctahedron
import Canon.Published2.ShadowOctahedron

/-!
# The pieces of the complement of a fundamental shadow link as octahedra

A truncated tetrahedron without its edges is an octahedron without its vertices.  The proofs use one
homeomorphism between them, in barycentric coordinates.  The octahedron of the proofs is the
truncated tetrahedron of hyperbolic space with dihedral angles zero
(`Published2.KleinOctahedron.exampleCoord`), and their homeomorphism is the hyperbolic structure in
the official sense.

## Main statements

* `Published2.Links.FundamentalShadowLink.isIdealStructure_blowUpHomeomorph`
-/

open FundamentalShadowLink (blowUpHomeomorph blowUp_eq_zero_iff blowUp_eq_two_thirds_iff)
open Published2.KleinOctahedron Published2.ShadowOctahedron

namespace Published2.Links.FundamentalShadowLink

/-- **The homeomorphism of the proofs is the official hyperbolic structure.** -/
theorem isIdealStructure_blowUpHomeomorph : IsIdealStructure Published3.octahedronExample
    (exampleCoord.trans (blowUpHomeomorph.trans openPieceHomeomorph)) :=
  ⟨angles_octahedronExample, fun i x =>
    ⟨(blowUp_eq_zero_iff (exampleCoord x).2 i).trans (exampleCoord_eq_zero_iff x i),
      (blowUp_eq_two_thirds_iff (exampleCoord x).2 i).trans (exampleCoord_eq_half_iff x i)⟩⟩

end Published2.Links.FundamentalShadowLink
