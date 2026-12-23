/-
Counts in which one disc has the longest letter.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Kinds

/-!
# Leading discs

For a small change of the data the chord near a given one is the letter of exactly one disc of the
cobordism, and the letters of all other discs are shorter.

## Main definitions

* `KnotContact.DiscKind.Count.HasLeadingDisc`: this property.
-/

noncomputable section

namespace KnotContact

/-- One disc of the count at `a` has the single letter `y`, and the letters of the others have
smaller rank. -/
def DiscKind.Count.HasLeadingDisc {X Y : Type} {𝒟 : DiscKind X Y} (C : 𝒟.Count) (w : Y → ℕ)
    (a : X) (y : Y) : Prop :=
  ∃ i : C.index a, (𝒟.arity (C.disc i) = 1 ∧ ∀ j, 𝒟.chord (C.disc i) j = y) ∧
    ∀ i' : C.index a, i' ≠ i → ∀ j, w (𝒟.chord (C.disc i') j) < w y

end KnotContact

end
