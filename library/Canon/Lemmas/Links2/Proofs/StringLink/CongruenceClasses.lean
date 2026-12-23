/-
Congruence of tangles in a slab without fixed lines and `C_k`-equivalence of classes of string
links.
-/
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Degree
import Canon.Clasper.StringLinkCkMonoid
import Canon.Lemmas.Links2.Proofs.Clasper.SimpleCEquivalence
import Canon.Lemmas.Links2.Proofs.StringLink.BoxCongruence
import Canon.Lemmas.Links2.Proofs.StringLink.ClassMoves
import Canon.Lemmas.Links2.Proofs.StringLink.SlabCongruence

/-!
# Congruence of tangles and `C_k`-equivalence

The proofs compare tangles in the slab `ℝ² × [0, 1]` by congruence modulo box moves of weight at
least `N`.  Without fixed lines the braid of a tree with `k + 1` leaves has weight `2 * k`, so only
half of the weight, rounded up, matters.  The tangles are the string links over the plane in
vertical position, and congruence modulo weight `N` is `C_k`-equivalence of their classes, where `k`
is half of `N`, rounded up, and at least `1`.

## Main result

* `Published2.Links.SlabTangle.isCongruent_iff`
-/

open Clasper
open scoped Manifold

namespace Published2.Links.SlabTangle

variable {n : ℕ}

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Without fixed lines only half of the weight, rounded up, matters. -/
theorem isCongruent_iff_degree (N : ℕ) (γ γ' : Canon.SlabTangle n 0) :
    γ.IsCongruent N γ' ↔ γ.IsCongruent (2 * max 1 ((N + 1) / 2)) γ' := by
  refine ⟨fun h => ?_, fun h => h.of_le (by omega)⟩
  obtain ⟨a, rfl | rfl⟩ := N.even_or_odd'
  · rcases a with _ | a
    · exact (Canon.SlabTangle.isCongruent_one γ γ').succ_of_odd (a := 0)
    · exact h.of_le (by omega)
  · exact h.succ_of_odd.of_le (by omega)

/-- **Congruence of tangles is `C_k`-equivalence of string links.** Without fixed lines two tangles
are congruent modulo box moves of weight `N` exactly when the classes of their string links are
`C_k`-equivalent, where `k` is half of `N`, rounded up, and at least `1`.  The orientation of the
plane does not matter. -/
theorem isCongruent_iff (o : Manifold.Orientation (𝓡 2) (surface n 0)) (N : ℕ)
    (γ γ' : Canon.SlabTangle n 0) :
    γ.IsCongruent N γ' ↔ StringLinkClass.cEquiv o (feet n 0) (max 1 ((N + 1) / 2))
      (StringLinkClass.mk (equiv γ)) (StringLinkClass.mk (equiv γ')) := by
  have hk : 1 ≤ max 1 ((N + 1) / 2) := le_max_left _ _
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = 3 := by simp
  rw [isCongruent_iff_degree]
  refine Iff.trans ⟨cEquivalent_of_isCongruent o hk,
    SlabCongruence.isCongruent_of_cEquivalent o hk⟩ ?_
  rw [SimpleMoves.cEquivalent_iff_simpleCEquivalent hE hk]
  exact (Links.Clasper.eqvGen_isSimpleCStep_iff o _ _ _).symm

end Published2.Links.SlabTangle
