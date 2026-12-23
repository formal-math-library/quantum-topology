/-
The parity of one operator is that of its class.
-/
import Mathlib.Algebra.Field.ZMod
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingClasses

/-!
# The parity of a class of operators

## Main results

* `FurtherProofs.InstantonKnot.IsOperatorClass.hasParity_of_mem`: the parity of one operator is
  that of its class.
-/

open scoped ContDiff
open Set Function Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **The parity** of one operator is that of its class. -/
theorem IsOperatorClass.hasParity_of_mem {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    {𝒟 : Set (E →L[ℝ] F)} (h : IsOperatorClass 𝒟) {T : E →L[ℝ] F} (hT : T ∈ 𝒟) {e : ZMod 2}
    (he : ∀ {p q : ℕ} (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)), corner S = T →
      S.IsInvertible → ((p + q : ℕ) : ZMod 2) = e) : HasParity 𝒟 e := by
  obtain ⟨f, hf⟩ := h.exists_hasParity
  obtain ⟨p, q, S, rfl, hi⟩ := h.exists_corner_eq hT
  rwa [← (hf hT hi).symm.trans (he S rfl hi)]

end FurtherProofs.InstantonKnot
