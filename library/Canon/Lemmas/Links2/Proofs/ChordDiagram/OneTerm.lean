import Canon.ChordDiagram.WeightSystemRelations
import Canon.Lemmas.ChordDiagram.ChordsMeet
import Canon.Lemmas.Links2.Proofs.ChordDiagram.Unframed

/-!
# The one-term relations: the two versions agree

The chord diagrams with `n` chords on one circle of the proofs are the official ones, and the
diagrams with an isolated chord are the same. So a function on these diagrams satisfies the
one-term relations of the proofs exactly when it satisfies the official ones. On any number of
circles the one-term relations of the proofs ask a function to vanish on the official diagrams
with an isolated chord.

## Main results

* `Published2.Links.ChordDiagram.satisfiesOneTerm_iff`: the one-term relations on one circle.
* `Published2.Links.ChordDiagram.satisfiesOneTerm_circles_iff`: on any number of circles.
-/

namespace Published2.Links.ChordDiagram

open Canon.FiniteType (SatisfiesOneTerm)
open _root_.ChordDiagram (OnCircles IsFramingIndependent otherEquiv)

/-- On `k` circles a function satisfies the one-term relations of the proofs exactly when it
vanishes on the official diagrams with an isolated chord. -/
theorem satisfiesOneTerm_circles_iff {k n : ℕ} {M : Type*} [AddCommGroup M]
    (f : {D : OnCircles k // D.order = n} → M) :
    SatisfiesOneTerm (fun D => f (otherEquiv k n D)) ↔ ∀ D, D.1.HasIsolatedChord → f D = 0 := by
  constructor
  · intro h D hD
    obtain ⟨D, rfl⟩ := (otherEquiv k n).surjective D
    exact h D ((hasIsolatedChord_ofOther_iff D).1 hD)
  · exact fun h D hD => h _ ((hasIsolatedChord_ofOther_iff D).2 hD)

/-- **A function on the chord diagrams with `n` chords on one circle satisfies the one-term
relations of the proofs exactly when it satisfies the official ones.** -/
theorem satisfiesOneTerm_iff {R : Type*} [CommRing R] {n : ℕ}
    (f : {D : OnCircles 1 // D.order = n} → R) :
    SatisfiesOneTerm (fun D => f (otherEquiv 1 n D)) ↔ IsFramingIndependent R n f := by
  rw [satisfiesOneTerm_circles_iff]
  constructor
  · rintro h w hw e ⟨a, ha, hno⟩
    exact h ⟨_, e⟩ (OnCircles.hasIsolatedChord_mk_of_meets_no_other hw ha hno)
  · rintro h ⟨D, hD⟩ hiso
    obtain ⟨w, hw, rfl, hno⟩ := hiso.exists_meets_no_other
    exact h w hw hD hno

end Published2.Links.ChordDiagram
