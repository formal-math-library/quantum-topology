/-
Two descriptions of the weak gradient on an open set of the coordinate space.
-/
import Canon.Lemmas.Gauge.NahmPole.WeakChain
import Canon.Published2.WeakDerivative

/-!
# Weak gradients on the coordinate space

The proofs on the Nahm pole test a weak gradient on an open set of `ℝ⁴` by integration by parts
alone, and assume the functions to be locally integrable where they need it.  The published notion
has that as part of it.

## Main results

* `Published2.Links.NahmPole.isWeakGradientOn_iff`: the two notions agree for locally integrable
  functions on an open set.
-/

namespace Published2.Links.NahmPole

open MeasureTheory

/-- For functions with values in a real Banach space, the `g i` form the published weak gradient of
`f` on a subset `O` of `ℝ⁴`, in the sense of `Published2.WeakDerivative.IsWeakGradientOn`, exactly
when the set is open, all the functions are locally integrable on it and the integrations by parts
of `KapustinWitten.IsWeakGradientOn` hold. -/
theorem isWeakGradientOn_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (O : Set KapustinWitten.Coord) (f : KapustinWitten.Coord → V)
    (g : Fin 4 → KapustinWitten.Coord → V) :
    WeakDerivative.IsWeakGradientOn O f g ↔
      IsOpen O ∧ LocallyIntegrableOn f O ∧ (∀ i, LocallyIntegrableOn (g i) O) ∧
        KapustinWitten.IsWeakGradientOn O f g := by
  refine ⟨fun h => ⟨(h 0).isOpen, (h 0).locallyIntegrableOn,
    fun i => (h i).locallyIntegrableOn_deriv, fun w h1 h2 h3 i => ?_⟩,
    fun ⟨h1, h2, h3, h4⟩ i => ⟨h1, h2, h3 i, fun w hw hc hs => ?_⟩⟩
  · rw [(h i).integral_smul w h1 h2 h3, neg_neg]
  · rw [h4 w hw hc hs i, neg_neg]

end Published2.Links.NahmPole
