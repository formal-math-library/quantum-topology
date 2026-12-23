/-
The weights of the modules of the dual category O*.
-/
import Canon.Lemmas.FurtherNotions.DualCategoryO.FiniteDual

/-!
# The weights of the modules of `O*`

A module of category `O` is the sum of finite-dimensional weight spaces, and its weights lie below
finitely many weights.  For the dual category `O*` they lie above finitely many weights.

## Main statements

* `FurtherNotions.GradedDual.isCategoryODual_iff_weightSpace`.
-/

open QuantumGroup QuantumGroup.QuantumAffine
open scoped ModuleCat

namespace FurtherNotions.GradedDual

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- **A module lies in `O*`** if and only if it is the sum of its weight spaces, these are
finite-dimensional, and the weights lie in finitely many cones `λ + ∑_i ℕ α_i`. -/
theorem isCategoryODual_iff_weightSpace (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (V : ModuleCat.{0} (borel C q)) :
    IsCategoryODual C q V ↔ (⨆ ω : I → ℂˣ, QuantumAffine.Borel.weightSpace C q V ω) = ⊤ ∧
      (∀ ω : I → ℂˣ, Module.Finite ℂ (QuantumAffine.Borel.weightSpace C q V ω)) ∧
        ∃ S : Finset (I → ℂˣ), ∀ ω : I → ℂˣ, QuantumAffine.Borel.weightSpace C q V ω ≠ ⊥ →
          ∃ bot ∈ S, ∃ n : I → ℕ, ω = bot *
            ∏ i, QuantumAffine.Borel.weightCharacter C q (fun j => C.cartan j i) ^ n i := by
  refine ⟨fun ⟨D, hD, hO⟩ => ⟨hD.1, (isCategoryO_iff hD).1 hO⟩, fun ⟨htop, hV⟩ => ?_⟩
  obtain ⟨D, hD⟩ := exists_isGradedDual hC hind hq V htop
  exact ⟨D, hD, (isCategoryO_iff hD).2 hV⟩

end FurtherNotions.GradedDual
