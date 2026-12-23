import Canon.Lemmas.FurtherTheory.MonoidalFunctorModule.ActionFormula
import Canon.Lemmas.LanglandsTheory.RankOne.LeftTensored

/-!
# The action from the right through a monoidal functor

A monoidal functor `f : A ⟶ B` is one between the reverses, and the module category over the
reverse of `A` that it gives has the action `(a, b) ↦ b ⊗ f a`.

## Main results

* `FurtherTheory.ModuleAlong.exists_right_action`: the action is `(a, b) ↦ b ⊗ f a`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat

namespace FurtherTheory.ModuleAlong

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

/-- **The action of the reverse is `(a, b) ↦ b ⊗ f a`.** -/
theorem exists_right_action (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hf : IsMonoidalFunctor p q f) :
    ∃ (F : (deltaUnderlying 1 (reversedMonoidal p) : SSet.{u}) ⟶ deltaUnderlying 1 q)
      (S : (tensoredUnderlying (reversedMonoidal p)
        (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f) : SSet.{u}) ⟶ deltaUnderlying 1 q),
      F ≫ (deltaUnderlying 1 q).ι = (deltaUnderlying 1 (reversedMonoidal p)).ι ≫ f ∧
        InfinityCat.IsEquivalence S ∧ ∀ T T', IsActionFunctor (reversedMonoidal p)
          (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f) T → IsMonoidalProduct q T' →
            AreNaturallyEquivalent (T ≫ S) (lift (snd _ _ ≫ S) (fst _ _ ≫ F) ≫ T') :=
  let ⟨F, S, hF, _, hS, h⟩ := ModuleReversal.exists_reversed_formula hp hq hf
  ⟨F, S, hF, hS, h⟩

end FurtherTheory.ModuleAlong
