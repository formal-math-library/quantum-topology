/-
Every knot has data with the triple of cords.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.CordData
import Canon.Lemmas.FurtherProofs.KnotContact.Top.Proofs.ConormalKnot

/-!
# The triple of cords of a knot

Every knot is the closure of a braid word, and so it is isotopic to a thin knot round the origin
that has data with the triple of cords.

## Main results

* `KnotContact.exists_isotopicB_hasCordTriple`
-/

namespace KnotContact

/-- Each knot is isotopic to one with data whose triple is the triple of cords. -/
theorem exists_isotopicB_hasCordTriple (K : SpaceKnot) : ∃ K₁ : SpaceKnot,
    K₁.IsotopicB K ∧ ∃ D : LinkChoices K₁, D.HasCordTriple := by
  obtain ⟨n, β, hn, -, hβ⟩ := Braid.exists_isClosure_even 2 K
  obtain ⟨w, rfl⟩ := Braid.BraidGroup.exists_word β
  obtain ⟨K₁, hK₁, D, hD⟩ := Thin.exists_hasCordTriple hn ⟨by omega, hβ.sameCycle_toPerm⟩
  exact ⟨K₁, Knot.Link.equivalent_iff_isotopic.1 (hK₁.equivalent hβ), D, hD⟩

end KnotContact
