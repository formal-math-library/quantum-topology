import Canon.Lemmas.Lee.Corner
import Canon.Published2.LeeHomology.Generator

/-!
# Lee's generators in the proofs

The proofs attach to a colouring of the circles of the all-zero smoothing a tensor product of the
vectors `1 + x` and `1 - x`.  In the official notation these are `a` and `-b`, so that the chain is
Lee's generator, up to a sign.

## Main statements

* `Published2.Links.Lee.cornerChain_eq_smul_generator`: the chain of the proofs and Lee's generator.
-/

open Diagram KhovanovB

namespace Published2.Links.Lee

/-- **Lee's generators of the all-zero smoothing**: the chain that the proofs attach to a colouring
of its circles is the official generator with these labels, times `-1` for each circle labelled
`b`. -/
theorem cornerChain_eq_smul_generator {D : PD} (κ : D.Circle (fun _ => false) → Bool) :
    LeeCorner.cornerChain (Circ := D.Circle) κ ∘ EnhancedState.equivSigma D =
      (∏ C, if κ C then (-1 : ℚ) else 1) • LeeHomology.generator ⟨fun _ => false, κ⟩ := by
  funext ⟨s, l⟩
  rw [Function.comp_apply, Pi.smul_apply, smul_eq_mul, LeeHomology.generator, Finset.sum_apply]
  by_cases hs : s = fun _ => false
  · subst hs
    rw [Finset.sum_eq_single l (fun l' _ hl => ?_) (by simp)]
    · refine (LeeCorner.cornerChain_mk κ l).trans ?_
      rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, ← Finset.prod_mul_distrib,
        CubeCommutes.labelWeight, Int.cast_prod]
      refine Finset.prod_congr rfl fun C _ => ?_
      change _ = _ * if κ C = true ∧ l C = false then (-1 : ℚ) else 1
      cases κ C <;> cases l C <;> simp [CubeCommutes.hadamard]
    · rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
      simpa using hl.symm
  · rw [Finset.sum_eq_zero fun l' _ => ?_, mul_zero]
    · exact LeeCorner.cornerChain_of_ne κ hs
    · rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
      exact fun h => hs (congrArg EnhancedState.state h)

end Published2.Links.Lee
