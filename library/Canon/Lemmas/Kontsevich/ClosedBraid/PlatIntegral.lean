/-
The Kontsevich integral of the plat of a closed braid.
-/
import Canon.Lemmas.Kontsevich.Rationality.Final
import Canon.Lemmas.StrandChord.PlatAssociator

/-!
# The Kontsevich integral of a closed braid as a plat closure

A closed braid is isotopic to the hierarchical plats of its word at all small scales; their
Kontsevich integral does not depend on the scale and is the plat closure of the word, for any
associator, as the plat closure does not depend on the associator.

## Main results

* `Kontsevich.exists_isotopicB_integral_eq_comb`: a closed braid is isotopic to a Morse link
  whose Kontsevich integral is the plat closure of the word, with twice as many critical points
  on a component as the cycle of its base slot has slots.
-/

open scoped Manifold Topology

noncomputable section

namespace Kontsevich

open ChordDiagram Filter Set Braid LinkInvariance StrandChord Plat

variable {n k : ℕ}

/-- **The Kontsevich integral of a closed braid.** The closed braid `C` of a word `w`, from the
base slots `f`, is isotopic to a Morse link whose component number `i` has twice as many critical
points as the cycle of `f i` has slots and whose Kontsevich integral is the plat closure of the
plat word of the reversed word, for any associator. -/
theorem exists_isotopicB_integral_eq_comb (hKZ : IsAssociator ℂ kzAssociator)
    {Φ : CompletedChordAlgebra ℂ (Fin 3)} (h : IsAssociator ℂ Φ)
    {w : List (Fin (n - 1) × Bool)} {f : Fin k → Fin n} {C : Link3 k}
    (hC : Braid.IsClosedBraidFrom w f C) :
    ∃ L' : Link3 k, C.IsotopicB L' ∧ L'.IsMorse ∧
      (∀ i, numCritical L' i = 2 * Function.minimalPeriod (strandPerm w) (f i)) ∧
      integral L' = StrandChord.Plat.comb h (platWord w.reverse) f := by
  obtain ⟨g, ε₀, hf, hε₀, hex⟩ := exists_hierDatum_of_isClosedBraidFrom hC
  refine exists_isotopicB_integral_eq_of_tendsto
    (fun _ _ _ _ h => LinkInvariance.finalIntegral_eq_of_isotopic h) hε₀
    (fun ε m => ((hierDatum (platWord w.reverse) ε).picture f g).term m) _ _
    (fun ε hε => ?_) fun m ℓ => ?_
  · obtain ⟨L', hiso, hM, hP, hnum⟩ := hex ε hε
    refine ⟨L', hiso, hM, fun i => (hnum i).trans ?_,
      fun m => hP.integral_term_eq (hP.isMorseLike hM) m⟩
    show 2 * Function.minimalPeriod (slotPerm (BraidGroup.toPerm (2 * n)
      (BraidGroup.mk (2 * n) (FreeGroup.mk (platWord w.reverse))))) (f i) = _
    rw [toPerm_platWord_reverse, slotPerm_evenPerm]
  · rw [StrandChord.Plat.comb_eq hKZ h]
    exact tendsto_term hKZ (isPlatWord_platWord _) hf m ℓ

end Kontsevich

end
