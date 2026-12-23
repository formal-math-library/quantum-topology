/-
The holonomy in the completed enveloping algebra is group-like.
-/
import Canon.Lemmas.KZ.LoopEnvelopingHopf

/-!
# Group-like holonomy

The holonomy of every class of loops is a group-like element of the completed
enveloping algebra of the Drinfeld–Kohno Lie algebra.

## Main results

* `KZ.completedComul_envelopingHolonomy`.
-/

open MonoidAlgebra ChordDiagram.DrinfeldKohnoLieAlgebra

noncomputable section

namespace KZ

variable {n : ℕ} {x : TopCat.configurationSpace (Fin n) ℂ}

/-- **The holonomy is group-like.** -/
theorem completedComul_envelopingHolonomy (g : LoopGroup x) :
    completedComul ℂ n (envelopingHolonomy x g) =
      completedIncludeLeft ℂ n (envelopingHolonomy x g) *
        completedIncludeRight ℂ n (envelopingHolonomy x g) := by
  obtain ⟨e, e₂, he, -, -, hc, hl, hr, -⟩ := exists_completedHopfEquiv x
  rw [← he, hc, hl, hr, ← map_mul]
  refine congrArg e₂ (Group.GroupAlgebraCompletion.ext ℂ _ fun m => ?_)
  have hp : Group.GroupAlgebraCompletion.proj ℂ _ m
      (Group.GroupAlgebraCompletion.of ℂ _ (single g (1 : ℂ))) =
        Ideal.Quotient.mk _ (single g (1 : ℂ)) := rfl
  rw [map_mul, Group.GroupAlgebraCompletion.comul, Group.GroupAlgebraCompletion.includeLeft,
    Group.GroupAlgebraCompletion.includeRight, Group.GroupAlgebraCompletion.proj_map _ hp,
    Group.GroupAlgebraCompletion.proj_map _ hp, Group.GroupAlgebraCompletion.proj_map _ hp,
    ← map_mul]
  simp [mapDomainAlgHom_apply, single_mul_single]

end KZ

end
