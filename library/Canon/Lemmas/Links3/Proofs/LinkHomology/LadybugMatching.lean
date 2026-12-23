import Canon.Bridge.Proofs.LinkHomology.Generators
import Canon.Khovanov.Ladybug
import Canon.Lemmas.Khovanov.LadybugLeft
import Canon.Other.Proofs.LinkHomology.Spectrum.KhovanovFunctor

/-!
# The ladybug matching

Some proofs match the circles of a ladybug configuration by the slots `0` and `2` of its first
crossing (`Canon.LinkHomology.ladybugSlots`). In the code read from a planar diagram this is the
official matching `KhovanovB.LadybugMatched`, that of the right pair.

## Main results

* `Published3.Links.LadybugMatching.ladybugMatched_iff`: the matching.
-/

open Diagram Diagram.PD Canon.LinkHomology

namespace Published3.Links.LadybugMatching

variable (E : Canon.UnorientedDiagram) (h : E.IsPlanar)

/-- In a code read from a diagram a `0`-smoothing joins the dart `0` to the dart `1` and the dart
`2` to the dart `3`. -/
theorem smooth_eq_succ_iff (s : (ofUnoriented E h).State) {a : Fin E.numCrossings}
    (ha : s a = false) (i : ZMod 4) :
    (ofUnoriented E h).smooth s (a, i) = (a, i + 1) ↔ i = 0 ∨ i = 2 := by
  have key : ∀ i : Fin 4, (![1, 0, 3, 2] : Fin 4 → Fin 4) i = i + 1 ↔ i = 0 ∨ i = 2 := by decide
  have hm : a ∉ trueSet (n := E.numCrossings) s := by
    simpa [trueSet] using ha
  have e : (ofUnoriented E h).smooth s (a, i) = (a, (![1, 0, 3, 2] : Fin 4 → Fin 4) i) :=
    (smooth_ofUnoriented E h s (a, i)).trans (Prod.ext rfl (if_neg hm))
  exact ⟨fun he => (key i).1 (congrArg Prod.snd (e.symm.trans he)),
    fun hi => e.trans (Prod.ext rfl ((key i).2 hi))⟩

/-- **The ladybug matching.** In a state with the `0`-smoothing at the first crossing two circles
are matched exactly when one of the slots `0` and `2` of that crossing lies on both of them. -/
theorem ladybugMatched_iff (s : (ofUnoriented E h).State) {a b : Fin E.numCrossings}
    (ha : s a = false) (Z₁ : (ofUnoriented E h).Circle (Function.update s a true))
    (Z₂ : (ofUnoriented E h).Circle (Function.update s b true)) :
    KhovanovB.LadybugMatched (ofUnoriented E h) s a b Z₁ Z₂ ↔ ∃ x ∈ ladybugSlots false a,
      Z₁ = (ofUnoriented E h).dartCircle (Function.update s a true) x ∧
        Z₂ = (ofUnoriented E h).dartCircle (Function.update s b true) x := by
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    refine ⟨(a, i), ?_, h1, h2⟩
    rcases (smooth_eq_succ_iff E h s ha i).1 hi with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · rintro ⟨x, hx, h1, h2⟩
    obtain rfl | rfl : x = (a, 0) ∨ x = (a, 2) := by simpa [ladybugSlots] using hx
    · exact ⟨0, (smooth_eq_succ_iff E h s ha 0).2 (Or.inl rfl), h1, h2⟩
    · exact ⟨2, (smooth_eq_succ_iff E h s ha 2).2 (Or.inr rfl), h1, h2⟩

end Published3.Links.LadybugMatching
