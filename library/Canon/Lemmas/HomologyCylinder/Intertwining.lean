/-
Intertwining homeomorphisms of homology cylinders.
-/
import Canon.HomologyCylinder.Equivalence
import Canon.Lemmas.HomologyCylinder.OrientationClass

/-!
# Intertwining homeomorphisms

An intertwining homeomorphism of homology cylinders is an equivalence, as the orientation of a
cylinder is fixed by its two embeddings.

## Main results

* `HomologyCylinder.equivalent_of_homeomorph`.
-/

noncomputable section

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g}

/-- **An intertwining homeomorphism is an equivalence** of homology cylinders. -/
theorem equivalent_of_homeomorph {P Q : HomologyCylinder S} (h : P.carrier ≃ₜ Q.carrier)
    (hp : ∀ x, h (P.plus x) = Q.plus x) (hm : ∀ x, h (P.minus x) = Q.minus x) :
    Equivalent P Q :=
  ⟨h, hp, hm, map_fundamentalClass_eq h hp hm⟩

end HomologyCylinder

end
