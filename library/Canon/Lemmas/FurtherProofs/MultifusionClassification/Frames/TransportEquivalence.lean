/-
The transport of realised algebroids along weak equivalences out of complete contexts.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Lifts
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Path

/-!
# Transport along weak equivalences of complete contexts

A weak equivalence out of a complete context is a section of a strictly surjective one, followed by
a strictly surjective one, and algebroids lift along both.

## Main results

* `isWeakEquivalence_transport`: the transport of realised algebroids along a weak equivalence out
  of a complete context is a weak equivalence of nerves.
-/

universe u

open CategoryTheory HigherFusion HigherCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k]

/-- **The transport along a weak equivalence out of a complete context** is a weak equivalence of
nerves. -/
theorem isWeakEquivalence_transport {z z' : BimoduleContext k 0} (θ : z ⟶ z')
    (hz : isComplete z) : IsWeakEquivalence (nerveMap (RealizedAlgebroid.transport θ)) := by
  obtain ⟨P, s, p, q, hp, rfl, hps, hqs⟩ := exists_path θ hz
  have h : IsWeakEquivalence (nerveMap (RealizedAlgebroid.transport s)) :=
    .of_comp_right (isWeakEquivalence_transport_of_surjective p hps) <| by
      change IsWeakEquivalence (nerveMap (RealizedAlgebroid.transport (s ≫ p)))
      rw [hp]
      exact isWeakEquivalence_id _
  exact h.comp (isWeakEquivalence_transport_of_surjective q hqs)

end FurtherProofs.MultifusionClassification
