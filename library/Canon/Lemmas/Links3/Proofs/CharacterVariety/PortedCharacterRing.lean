import Canon.Lemmas.Links3.Proofs.CharacterVariety.CharacterRing
import Canon.Lemmas.Port.Notions.CharacterVariety.Representation

/-!
# The universal character ring of the imported proofs

`Port.CharacterVariety.characterRing G`, the invariants of `SL₂(ℂ)` in the universal representation
algebra of a group, is isomorphic to the official universal character ring
`CharacterVariety.CharRing ℂ G`, the invariants of `GL₂(ℂ)`.
-/

namespace Published3.Links.CharacterRing

/-- **Universal character rings.**  There is exactly one isomorphism from the official universal
character ring of a group to `Port.CharacterVariety.characterRing` that sends the trace of the
universal matrix of each group element to the trace of its universal matrix in the other ring. -/
theorem existsUnique_charRing_equiv_ported (G : Type*) [Group G] :
    ∃! e : CharacterVariety.CharRing ℂ G ≃ₐ[ℂ] Port.CharacterVariety.characterRing G,
      ∀ g, (e (CharacterVariety.CharRing.tr ℂ G g) : Port.CharacterVariety.representationRing G) =
        (Port.CharacterVariety.universalMatrix G g).trace := by
  obtain ⟨e, he, h⟩ := existsUnique_charRing_equiv G
  exact ⟨e, fun g => congrArg Subtype.val (he g), fun e' he' => h e' fun g => Subtype.ext (he' g)⟩

end Published3.Links.CharacterRing
