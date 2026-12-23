/-
Signs of discs on a link for the capping operators of Ekholm, Etnyre, Ng and Sullivan.
-/
import Canon.Lemmas.KnotContact.LinkDiscSigns
import Canon.Lemmas.KnotContact.SourceCapping.LinkOperators

/-!
# Signs of discs on a link for the capping operators of the source

Each capping or cocapping operator of a chord of a link has the orientation of an operator of the
source.  A disc that is closed up by operators of the source has the sign that it has for capping
and cocapping operators with the same orientations.

## Main results

* `KnotContact.IsCapping.exists_sourceCapping`, `KnotContact.IsCocapping.exists_sourceCapping`: the
  orientations of all capping and cocapping operators.
* `KnotContact.LinkDisc.hasSumSign_iff_hasSign`: the signs of discs.
-/

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {c : LinkChord K p}
  {C : EndOperator}

variable (hl : IsLifted J) (h : HasMorseLinkChords K p)
include hl h

/-- **Every capping operator** has the orientation of an operator of the source, and all of these
have a sign against it. -/
theorem IsCapping.exists_sourceCapping (hC : IsCapping J c C) :
    (∃ S : SourceCapping (c.cappingEnds J false), S.completed.HasSign C (c.radial J) 1) ∧
      ∀ S : SourceCapping (c.cappingEnds J false), S.completed.IsComparable C (c.radial J) := by
  have hE := (c.exists_isStaticBeyond_iff false hC.2.1.1 hl).1 hC.2.1.2
  have hi : (C.index : ℤ) = (c.cappingEnds J false).index := by
    rw [c.index_cappingEnds, hC.1]
    rfl
  obtain ⟨P⟩ := c.nonempty_closingPath false hC.2.1.1 hl h
  exact ⟨P.exists_hasSign (hC.isCap h) hE hi 1,
    fun S => S.isComparable_completed (hC.isCap h) hE hi⟩

/-- **Every cocapping operator** has the orientation of an operator of the source, and all of these
have a sign against it. -/
theorem IsCocapping.exists_sourceCapping (hC : IsCocapping J c C) :
    (∃ S : SourceCapping (c.cappingEnds J true), S.completed.HasSign C (c.radial J) 1) ∧
      ∀ S : SourceCapping (c.cappingEnds J true), S.completed.IsComparable C (c.radial J) := by
  have hE := (c.exists_isStaticBeyond_iff true hC.2.2.1.1 hl).1 hC.2.2.1.2
  have hi : (C.index : ℤ) = (c.cappingEnds J true).index := by
    rw [c.index_cappingEnds, hC.2.1]
    exact Nat.cast_sub hC.1
  obtain ⟨P⟩ := c.nonempty_closingPath true hC.2.2.1.1 hl h
  exact ⟨P.exists_hasSign (hC.isCap h) hE hi 1,
    fun S => S.isComparable_completed (hC.isCap h) hE hi⟩

/-- **Discs on the link** that are closed up by operators `S` of the source, at negative and at
positive punctures, have the signs that they have for capping and cocapping operators with the same
orientations. -/
theorem LinkDisc.hasSumSign_iff_hasSign (D : LinkDisc K p J)
    {S : ∀ (b : Bool) (c : LinkChord K p), SourceCapping (c.cappingEnds J b)}
    {cap cocap : LinkChord K p → EndOperator} (hD : D.HasCappingOperators cap cocap)
    (hcap : ∀ c, (S false c).completed.HasSign (cap c) (c.radial J) 1)
    (hcocap : ∀ c, (S true c).completed.HasSign (cocap c) (c.radial J) 1) (σ : ℤˣ) :
    D.HasSumSign (S false D.top).completed
      (fun i => (S (D.isPositive i) (D.chord i)).completed) σ ↔ D.HasSign cap cocap σ := by
  refine D.hasSumSign_iff h hD ⟨(hD.1.exists_sourceCapping hl h).2 _, (S _ _).even_completed,
    hcap _⟩ (fun i => ?_) σ
  have h1 := hD.2 i
  rw [insertedAt]
  cases hi : D.isPositive i
  · exact ⟨(h1.1.exists_sourceCapping hl h).2 _, (S _ _).even_completed, hcap _⟩
  · exact ⟨((h1.2 hi).1.exists_sourceCapping hl h).2 _, (S _ _).even_completed, hcocap _⟩

end KnotContact

end
