import Canon.Bridge.Proofs.CharacterVariety.CharRing

/-!
# Universal representation rings, trace functions and characters

For a group `G` the library has the universal `SL₂` representation ring over any commutative ring,
`CharacterVariety.RepRing k G`, with the ring of its invariants under `GL₂(k)`,
`CharacterVariety.CharRing k G`.  The proofs use `Canon.CharacterVariety.representationRing G`, made
over the complex numbers from a longer list of relations, and its invariants under `SL₂(ℂ)`.  Over
the complex numbers these rings are the same for every group.

## Main results

* `Published2.Links.CharacterVariety.existsUnique_repRing_equiv`: the universal representation
  rings.
* `Published2.Links.CharacterVariety.exists_charRing_equiv`: the rings of invariants with the
  trace functions in them.
* `Published2.Links.CharacterVariety.characterVariety_eq`: the sets of characters, with the trace
  functions and the rings of functions on them.
-/

open Matrix
open scoped MatrixGroups

namespace Published2.Links.CharacterVariety

open _root_.CharacterVariety

variable (G : Type*) [Group G]

/-- **The two universal representation rings agree** for every group, over the complex numbers:
exactly one isomorphism of algebras carries the universal matrix of each element of the group to
its universal matrix. -/
theorem existsUnique_repRing_equiv :
    ∃! e : RepRing ℂ G ≃ₐ[ℂ] Canon.CharacterVariety.representationRing G,
      ∀ g, (RepRing.univMatrix ℂ G g).map e = Canon.CharacterVariety.universalMatrix G g := by
  refine ⟨repRingEquiv G, map_repRingEquiv_univMatrix G, fun e he => ?_⟩
  refine AlgEquiv.coe_toAlgHom_injective (RepRing.algHom_ext_univMatrix ℂ G fun g => ?_)
  exact (he g).trans (map_repRingEquiv_univMatrix G g).symm

/-- **The trace functions in the two universal character rings agree** for every group, over the
complex numbers: the isomorphism of the universal representation rings restricts to an isomorphism
of the rings of invariants, and this carries the trace of the universal matrix of each element of
the group to its trace. -/
theorem exists_charRing_equiv :
    ∃ (e : RepRing ℂ G ≃ₐ[ℂ] Canon.CharacterVariety.representationRing G)
      (e' : CharRing ℂ G ≃ₐ[ℂ] Canon.CharacterVariety.characterRing G),
      (∀ g, (RepRing.univMatrix ℂ G g).map e = Canon.CharacterVariety.universalMatrix G g) ∧
      (∀ x, (e' x : Canon.CharacterVariety.representationRing G) = e x) ∧
      ∀ g, e' (CharRing.tr ℂ G g) = Canon.CharacterVariety.traceElement G g := by
  refine ⟨repRingEquiv G, charRingEquiv G, map_repRingEquiv_univMatrix G, fun _ => rfl,
    fun g => Subtype.ext ?_⟩
  show repRingEquiv G (RepRing.univMatrix ℂ G g).trace =
    (Canon.CharacterVariety.universalMatrix G g).trace
  rw [← map_repRingEquiv_univMatrix, AddMonoidHom.map_trace (repRingEquiv G)]

/-- **The two sets of characters agree** for every group, and so do the trace functions on them and
the rings of functions that the trace functions generate. -/
theorem characterVariety_eq :
    Canon.CharacterVariety.characterVariety G = characterSet G ∧
      (∀ g, Canon.CharacterVariety.traceFunction G g = traceFunction g) ∧
      Canon.CharacterVariety.coordinateRing G = characterCoordinateRing G :=
  ⟨rfl, fun _ => rfl, rfl⟩

end Published2.Links.CharacterVariety
