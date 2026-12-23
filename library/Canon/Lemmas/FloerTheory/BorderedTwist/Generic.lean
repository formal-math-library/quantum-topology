/-
The type D structures of generic structures from their type A modules.
-/
import Canon.Lemmas.FloerTheory.BorderedTwist.TypeD

/-!
# Generic type D structures

A generic set of structures with type A modules, cut down to those whose counted sequences of
single chords are paths of steps, is a generic set of structures with type D structures; on it
equivalent modules give equivalent structures.

## Main results

* `FloerTheory.BorderedTwist.exists_typeD_of_generic`: generic existence.
* `FloerTheory.BorderedTwist.typeD_invariance_of_generic`: generic invariance.
-/

open scoped Manifold

namespace FloerTheory.BorderedTwist

open BorderedFloer BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- Generic structures have type D structures if they have type A modules. -/
theorem exists_typeD_of_generic
    (hA : H.HoldsForGenericStructure fun J => ∃ M, H.IsTypeAModule J M) :
    H.HoldsForGenericStructure fun J => ∃ N, H.IsTypeDStructure J N := by
  intro V hV hp hc
  obtain ⟨G, hG, hGd, hgood⟩ :=
    holdsForGenericStructure_and H holdsForGenericStructure_countsStepwise hA V hV hp hc
  refine ⟨G, hG, hGd, fun J hJ => ?_⟩
  obtain ⟨hpath, M, hM⟩ := hgood J hJ
  have := hM.fintype
  exact ⟨_, isTypeDStructure_module hpath hM⟩

/-- If generic structures of two diagrams have type A modules and these are equivalent, their type
D structures are equivalent. -/
theorem typeD_invariance_of_generic {H' : AnalyticBorderedDiagram Z}
    (hA : H.HoldsForGenericStructure fun J => ∃ M, H.IsTypeAModule J M)
    (hA' : H'.HoldsForGenericStructure fun J' => ∃ M', H'.IsTypeAModule J' M')
    (hinv : H.HoldsForGenericStructure fun J => H'.HoldsForGenericStructure fun J' =>
      ∀ M M', H.IsTypeAModule J M → H'.IsTypeAModule J' M' → M.IsHomotopyEquivalent M') :
    H.HoldsForGenericStructure fun J => H'.HoldsForGenericStructure fun J' =>
      ∀ N N', H.IsTypeDStructure J N → H'.IsTypeDStructure J' N' →
        N.IsHomotopyEquivalent N' := by
  intro V hV hp hc
  obtain ⟨G, hG, hGd, hgood⟩ := holdsForGenericStructure_and H
    (holdsForGenericStructure_and H holdsForGenericStructure_countsStepwise hA) hinv V hV hp hc
  refine ⟨G, hG, hGd, fun J hJ V' hV' hp' hc' => ?_⟩
  obtain ⟨⟨hpath, M, hM⟩, hJ'⟩ := hgood J hJ
  obtain ⟨G', hG', hGd', hgood'⟩ := holdsForGenericStructure_and H'
    (holdsForGenericStructure_and H' holdsForGenericStructure_countsStepwise hA') hJ'
    V' hV' hp' hc'
  refine ⟨G', hG', hGd', fun J' hJ' N N' hN hN' => ?_⟩
  obtain ⟨⟨hpath', M', hM'⟩, hMM'⟩ := hgood' J' hJ'
  exact isHomotopyEquivalent_typeD hpath hpath' hM hM' (hMM' M M' hM hM') hN hN'

end FloerTheory.BorderedTwist
