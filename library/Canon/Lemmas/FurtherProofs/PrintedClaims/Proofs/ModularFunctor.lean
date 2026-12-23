/-
Modular tensor categories give modular functors, as printed.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs

/-!
# Modular tensor categories give modular functors

The library proves that a modular tensor category determines a modular functor extended by it, and
that only modular categories do so.  The printed claim is the first half.  Here it stands on its
own.

## Main results

* `FurtherProofs.exists_extendedModularFunctor`: the printed claim.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace FurtherProofs

/-- **A modular tensor category over `ℂ` determines a modular functor extended by it**, in which
the fusion, braiding, twist and S-moves act by the associativity, braiding, twist and S-matrix
data of the category. -/
theorem exists_extendedModularFunctor {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsModular ℂ θ) (hC : IsSemisimple C ∧ Finite (TensorCat.SimpleClass C)) :
    ∃ r : ℂ, r ^ 2 = premodularDim ℂ θ ∧
      ∃ τ : ExtendedModularFunctor C θ hθ.1.2 hC, τ.HasModularData r :=
  (exists_extendedModularFunctor_of_isModular_proved θ hθ.1 hC).1 hθ

end FurtherProofs
