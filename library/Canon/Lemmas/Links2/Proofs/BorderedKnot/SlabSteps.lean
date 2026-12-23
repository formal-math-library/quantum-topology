/-
The steps between words of slabs and the isotopy of framed tangles.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Topology.CutInvariance
import Canon.Lemmas.Tangle.Ribbon.FTFunctor

/-!
# Steps between words of slabs are framed isotopies

A word of slabs draws a framed tangle from bottom to top, one crossing, cup or cap after the other.
The relation `BorderedKnot.SlabRel` lists moves of such words, and `BorderedKnot.WordSteps` says
that two words are joined by these moves and by plane isotopies, made inside a longer word and
between further strands.  Officially framed tangles are the morphisms of the category `TangleB.FT`,
up to isotopy.  Two words are joined by steps exactly if the framed tangles that they draw are
isotopic.

## Main results

* `Published2.Links.SlabSteps.map_ofWord_eq_of_slabRel`: the two sides of a move draw one tangle.
* `Published2.Links.SlabSteps.wordSteps_iff`: the moves generate the isotopy of framed tangles.
-/

open CategoryTheory Autonomous.WordCat TangleB TangleB.RibbonCat BorderedKnot

namespace Published2.Links.SlabSteps

variable {v w : List Bool} {W W' : List (Slab RibbonCat.sig)}

/-- The two sides of a move draw isotopic framed tangles. -/
theorem map_ofWord_eq_of_slabRel (h : SlabRel W W') (hW : IsPath v W w) (hW' : IsPath v W' w) :
    FT.classFunctor.map (ofWord W hW) = FT.classFunctor.map (ofWord W' hW') :=
  congrArg _ (ofWord_eq_of_slabRel h hW hW')

/-- Two words joined by steps are equal, or they are both words between the given sign words and
have one morphism in the presented ribbon category. -/
theorem eq_or_ofWord_eq (h : WordSteps v w W W') :
    W = W' ∨ ∃ (hW : IsPath v W w) (hW' : IsPath v W' w), ofWord W hW = ofWord W' hW' := by
  induction h with
  | rel A B h =>
    obtain ⟨hA, hB, p, u, u', q, L, R, hu, rfl, rfl⟩ := h
    exact .inr ⟨hA, hB, RibbonCat.ofWord_eq_of_window hA hB fun _ _ h h' =>
      BorderedKnot.ofWord_eq_of_window hu h h'⟩
  | refl A => exact .inl rfl
  | symm A B _ ih => exact ih.imp Eq.symm fun ⟨hA, hB, e⟩ => ⟨hB, hA, e.symm⟩
  | trans A B C _ _ ih ih' =>
    rcases ih with rfl | ⟨hA, hB, e⟩
    · exact ih'
    · rcases ih' with rfl | ⟨_, hC, e'⟩
      · exact .inr ⟨hA, hB, e⟩
      · exact .inr ⟨hA, hC, e.trans e'⟩

/-- **The moves generate the isotopy of framed tangles**: two words of slabs with the same ends are
joined by steps exactly if they draw isotopic framed tangles. -/
theorem wordSteps_iff (hW : IsPath v W w) (hW' : IsPath v W' w) :
    WordSteps v w W W' ↔
      FT.classFunctor.map (ofWord W hW) = FT.classFunctor.map (ofWord W' hW') := by
  refine ⟨fun h => congrArg _ ?_, fun h =>
    wordSteps_of_ofWord_eq hW hW' (FT.classFunctor_map_injective h)⟩
  rcases eq_or_ofWord_eq h with rfl | ⟨_, _, e⟩
  exacts [rfl, e]

end Published2.Links.SlabSteps
