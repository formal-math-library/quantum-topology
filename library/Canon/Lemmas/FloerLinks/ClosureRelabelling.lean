import Canon.Lemmas.Braid.ClosedBraid.Closure

/-!
# Closures of braids and renumbering of components

Whether two braids have isotopic closures does not depend on the numbering of the components of
the closures: a renumbered closure is a closure of the same braid.

## Main results

* `FloerLinks.exists_isotopic_closures_iff_equivalent`: two braids have closures that are
  isotopic with numbered components if and only if they have closures that are equivalent as
  oriented links with unnumbered components.
-/

open scoped Manifold
open Braid

namespace FloerLinks

variable {n n' m : ℕ}

/-- Two braids have closures that are isotopic componentwise if and only if they have closures
that are equivalent as oriented links whose components carry no numbering. -/
theorem exists_isotopic_closures_iff_equivalent (β : BraidGroup n) (β' : BraidGroup n') :
    (∃ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
      IsClosure β K ∧ IsClosure β' K' ∧ K.IsotopicB K') ↔
    ∃ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
      IsClosure β K ∧ IsClosure β' K' ∧ K.Equivalent K' := by
  constructor
  · rintro ⟨K, K', hK, hK', h⟩
    exact ⟨K, K', hK, hK', 1, h⟩
  · rintro ⟨K, K', hK, hK', σ, hσ⟩
    exact ⟨K.reindex σ, K', hK.reindex σ, hK', hσ⟩

end FloerLinks
