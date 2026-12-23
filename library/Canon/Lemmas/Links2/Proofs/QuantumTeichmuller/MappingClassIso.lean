/-
The isomorphism of Chekhov–Fock algebras induced by a symmetry: notion of the proofs, official one.
-/
import Canon.Lemmas.QuantumTeichmuller.Shadow.CoreSymmetry
import Canon.Published2.QuantumTeichmuller.MappingClassIso

/-!
# The isomorphism of Chekhov–Fock algebras induced by a symmetry of the Farey set

A diffeomorphism of the surface lifts to a symmetry of the Farey set.  The proofs and the official
notion identify the Chekhov–Fock algebra of an ideal triangulation with that of its image in the
same way, generator to generator.

## Main results

* `Published2.Links.QuantumTeichmuller.symmAlgEquiv_eq_mappingClassIso`: the two isomorphisms agree.
-/

namespace Published2.Links.QuantumTeichmuller

open FareySet FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] {k : Type*} [Field k]

/-- **The isomorphism induced by a diffeomorphism.**  Over every field, for every non-zero `q`,
every symmetry of the Farey set and every ideal triangulation, the isomorphism of the proofs between
the Chekhov–Fock algebras of the triangulation and of its image is the official one. -/
theorem symmAlgEquiv_eq_mappingClassIso (q : kˣ) (φ : orderNormalizer G C)
    (T : IdealTriangulation G p cusp ι) :
    symmAlgEquiv q φ T = Published2.QuantumTeichmuller.mappingClassIso q φ T :=
  rfl

end Published2.Links.QuantumTeichmuller
