/-
Flat pairs of logarithms are the points of the official cover.
-/
import Canon.Lemmas.Ptolemy.DecorationIndependenceFiveTerm
import Canon.RingTheory.KTheory.ExtendedBloch

/-!
# Flat pairs of logarithms

The proofs about Ptolemy coordinates call a pair `(a, b)` of complex numbers flat when
`exp a + exp b = 1`.  The official cover of `ℂ ∖ {0, 1}` consists of exactly these pairs.

## Main results

* `Published2.Links.ExtendedBloch.isFlat_iff`: the flat pairs are the points of
  `ExtendedBloch.Cover`.
-/

namespace Published2.Links.ExtendedBloch

/-- A pair of complex numbers is flat exactly when it is a point of the official cover of
`ℂ ∖ {0, 1}`. -/
theorem isFlat_iff (w : ℂ × ℂ) :
    Ptolemy.IsFlat w ↔ ∃ z : ExtendedBloch.Cover, (z : ℂ × ℂ) = w :=
  ⟨fun h => ⟨⟨w, h⟩, rfl⟩, fun ⟨z, h⟩ => h ▸ z.2⟩

end Published2.Links.ExtendedBloch
