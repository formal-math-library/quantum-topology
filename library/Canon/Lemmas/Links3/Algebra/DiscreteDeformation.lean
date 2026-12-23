/-
Formal deformations of a discrete algebra.
-/
import Canon.Lemmas.Hadic.SeriesTopology
import Canon.Published3.Algebra.FormalDeformation

/-!
# Formal deformations of a discrete algebra

If the algebra `B` is discrete, the topology of a formal deformation is the `h`-adic one, for which
a topologically free module is complete.

* `Published3.isFormalDeformation_bot_iff`: the formal deformations of a discrete algebra.
-/

namespace Published3

open PowerSeries

variable {k : Type*} [Field k] {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k B]
  {π : A →+* B}

/-- A formal deformation of a discrete algebra `B` is a topologically free algebra with the quotient
`B` modulo `h`. -/
theorem isFormalDeformation_bot_iff [Nontrivial B] :
    IsFormalDeformation k (⊥ : Ideal B) π ↔
      Hadic.IsTopologicallyFree k A ∧ (∀ (c : k) (a : A), π ((C c : k⟦X⟧) • a) = c • π a) ∧
        Function.Surjective π ∧ ∀ a, π a = 0 ↔ ∃ b, a = (X : k⟦X⟧) • b := by
  refine ⟨fun h => ⟨h.isTopologicallyFree, h.map_C_smul, h.surjective, h.map_eq_zero_iff⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, bot_ne_top, fun f hf => ?_, h₂, h₃, h₄⟩⟩
  obtain ⟨s, hs⟩ := h₁
  have := hs.isAdicComplete
  exact Hadic.existsUnique_limit_ker h₄ f hf

end Published3
