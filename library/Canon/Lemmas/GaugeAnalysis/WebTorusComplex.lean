/-
The instanton complex of the flat three-torus marked along a circle.
-/
import Canon.Lemmas.GaugeAnalysis.WebCriticalClass
import Canon.Lemmas.GaugeAnalysis.WebHomologyValues
import Canon.Lemmas.FurtherNotions.InstantonFloer.TorusHomology
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TorusGenerators

/-!
# The complex of the three-torus

On the flat three-torus marked along a coordinate circle no perturbation is needed.  There are two
generators, and no trajectory has index one.  So the homology with coefficients in `ZMod 2` has
dimension two.

## Main definition

* `GaugeAnalysis.WebTorusComplex.torusData`: the data.

## Main results

* `GaugeAnalysis.WebTorusComplex.card_criticalClass`: the number of generators.
* `GaugeAnalysis.WebTorusComplex.finrank_homology`: the dimension of the homology.
-/

open scoped Manifold ContDiff
open Set InstantonWeb
open InstantonFloer.Admissible.TorusModel (atlas metric)
open GaugeAnalysis.TwistedTorus
open FurtherNotions.InstantonFloer (even_of_hasIndex_torus)
open FurtherProofs.InstantonKnot.TorusClasses (isGoodUpTo_nil isIso_circleConnection_or)

noncomputable section

namespace GaugeAnalysis.WebTorusComplex

/-- The flat three-torus marked along a coordinate circle, without perturbation. -/
abbrev torusData : FloerData (𝓡 3) ∅ univ dualCircle :=
  ⟨atlas, isOriented_atlas, fun _ => convex_ball _ _, metric, [], isGoodUpTo_nil 2⟩

/-- **There are two generators.** -/
theorem card_criticalClass : Nat.card torusData.CriticalClass = 2 := by
  let f (b : Bool) : torusData.CriticalClass := Quot.mk _ <| bif b then
    ⟨circleConnection, zero_mem_criticalSet _⟩ else ⟨flippedConnection, zero_mem_criticalSet _⟩
  have hne : f true ≠ f false := fun h =>
    have ⟨τ, hτ⟩ := (criticalClass_eq_iff torusData _ _).1 h
    flippedConnection_not_isIso τ hτ
  rw [← Nat.card_eq_of_bijective f ⟨fun b b' h => ?_, fun x => ?_⟩, Nat.card_eq_fintype_card,
    Fintype.card_bool]
  · cases b <;> cases b'
    exacts [rfl, (hne h.symm).elim, (hne h).elim, rfl]
  · obtain ⟨c, rfl⟩ := Quot.exists_rep x
    rcases isIso_circleConnection_or c.2 with h | h
    · exact ⟨true, (Quot.sound h).symm⟩
    · exact ⟨false, (Quot.sound h).symm⟩

/-- **The homology has dimension two.** -/
theorem finrank_homology : Module.finrank (ZMod 2) torusData.homology = 2 := by
  have : Finite torusData.CriticalClass :=
    Nat.finite_of_card_ne_zero (by rw [card_criticalClass]; decide)
  have := Fintype.ofFinite torusData.CriticalClass
  obtain ⟨e⟩ := nonempty_homology_equiv_chain torusData fun x y =>
    ⟨fun ⟨_, _, _, _, _, h, _⟩ => Int.not_even_one (even_of_hasIndex_torus _ h)⟩
  rw [e.finrank_eq, Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card, card_criticalClass]

end GaugeAnalysis.WebTorusComplex

end
