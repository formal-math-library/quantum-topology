/-
The double of a string link is unique.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Doubling.Isotopy
import Canon.Lemmas.Kontsevich.Bracketed.Doubling
import Canon.Lemmas.Tangle.FramedEndSets

/-!
# The double of a string link is unique

The double of a framed string link along a strand does not depend on the word that draws the string
link: doubles of isotopic string links are isotopic.

## Main results

* `FurtherNotions.BracketedIntegral.IsDoubled.freeEndIsotopic`: doubles of isotopic string links.
* `FurtherNotions.BracketedIntegral.IsDoubled.isDoubled_iff`: the doubles of one string link.
* `FurtherNotions.BracketedIntegral.IsDoubled.fixedEndIsotopic`: the ends may be kept fixed.
-/

open FiniteTypeFoundations

namespace FurtherNotions.BracketedIntegral

variable {m : ℕ} {i : Fin m} {L M : FramedTangleB m 0} {L' M' : FramedTangleB (m + 1) 0}

/-- **Doubles of isotopic string links are isotopic.** -/
theorem IsDoubled.freeEndIsotopic (h : IsDoubled i L L') (h' : IsDoubled i M M')
    (e : L.FreeEndIsotopic M) : L'.FreeEndIsotopic M' := by
  obtain ⟨W, hW, hL, hL'⟩ := h
  obtain ⟨X, hX, hM, hM'⟩ := h'
  rw [← wordClass_flatMap_doubleSlab_eq hW hX ((hL.of_freeEndIsotopic e).eq hM) ⟨m, L, hL⟩] at hM'
  exact hL'.freeEndIsotopic hM'

/-- **The double is unique**: the doubles of a string link along a strand are the framed tangles
isotopic to one of them. -/
theorem IsDoubled.isDoubled_iff (h : IsDoubled i L L') :
    IsDoubled i L M' ↔ L'.FreeEndIsotopic M' := by
  refine ⟨fun h' => h.freeEndIsotopic h' (FramedTangleB.freeEndIsotopic_equivalence.refl L),
    fun e => ?_⟩
  obtain ⟨W, hW, hL, hL'⟩ := h
  exact ⟨W, hW, hL, hL'.of_freeEndIsotopic e⟩

/-- Doubles of isotopic string links that are string links over the same points, in boxes of the
same height, are isotopic with fixed ends. -/
theorem IsDoubled.fixedEndIsotopic {p : Fin (m + 1) → ℝ} (hL' : L'.toTangleB.IsStringLink p)
    (hM' : M'.toTangleB.IsStringLink p) (hh : L'.height = M'.height) (h : IsDoubled i L L')
    (h' : IsDoubled i M M') (e : L.FreeEndIsotopic M) : L'.FixedEndIsotopic M' := by
  refine (h.freeEndIsotopic h' e).fixedEndIsotopic_of_endPoints_eq (hL'.1.trans hM'.1.symm) hh
    (congrArg Set.range (funext fun x => ?_))
  obtain ⟨j, _ | _⟩ := x
  · exact (hL'.2 j).1.trans ((congrArg (fun h => (p j, 0, h)) hh).trans (hM'.2 j).1.symm)
  · exact (hL'.2 j).2.trans (hM'.2 j).2.symm

end FurtherNotions.BracketedIntegral
