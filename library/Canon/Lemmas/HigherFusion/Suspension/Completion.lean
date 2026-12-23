/-
The linear comparison of the completion of a delooping with module categories.
-/
import Canon.Lemmas.TensorCat.Suspension.SeparableCompletion
import Canon.CategoryTheory.Monoidal.Module.SemisimpleCat.Linear

/-!
# The completion of the delooping as a linear equivalence

The pseudofunctor from separable monads of the delooping of a fusion category `B` to left module
categories, wrapping followed by left modules and tensoring with bimodules, is linear on
2-morphisms and is an equivalence.

## Main definitions and results

* `HigherFusion.Suspension.completion`: the pseudofunctor.
* `HigherFusion.Suspension.completion_isEquivalence`: it is an equivalence.
* `HigherFusion.Suspension.completion_map₂_add_smul`: it is linear on 2-morphisms.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite Bicategory Limits
open CategoryTheory.Bicategory.SeparableMonad
open TensorCat

noncomputable section

namespace HigherFusion.Suspension

/-- The transformation of a bimodule map is linear in the map. -/
theorem leftModMap₂_add_smul (k : Type w) [Field k] {A : Type u} [Category.{v} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    [TensorCat.IsMultifusion k A] [IsIdempotentComplete A] [HasCoequalizers A]
    [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    {P Q : SeparableMonad (MonoidalDelooping A)} {M N : P ⟶ Q} (η θ ζ : M ⟶ N) (c : k)
    (h : (bimodHom ζ).hom = (bimodHom η).hom + c • (bimodHom θ).hom) :
    leftModMap₂ k ζ = leftModMap₂ k η + c • leftModMap₂ k θ := by
  refine leftModMap_hom_ext k fun X => ?_
  change _ = (tensorData M).π X ≫
    (((leftModMap₂ k η).1.app X).hom + c • ((leftModMap₂ k θ).1.app X).hom)
  rw [π_leftModMap₂, Preadditive.comp_add, Linear.comp_smul, π_leftModMap₂, π_leftModMap₂, h,
    MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.add_comp,
    Linear.smul_comp]

variable (k : Type w) [Field k] (B : Type (max u v)) [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear

variable [∀ a b : MonoidalSingleObj B, IsIdempotentComplete (a ⟶ b)]
  [TensorCat.IsMultifusion k Bᴹᵒᵖ] [IsIdempotentComplete Bᴹᵒᵖ]
  [∀ a b : MonoidalSingleObj Bᴹᵒᵖᴹᵒᵖ, IsIdempotentComplete (a ⟶ b)]
  [HasCoequalizers Bᴹᵒᵖ] [∀ X : Bᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Bᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The comparison of the completion of the delooping with the left module categories. -/
def completion :
    SeparableMonad (MonoidalSingleObj B) ⥤ᵖ SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ :=
  (doubleMop (C := B)).comp (leftModPseudofunctor k Bᴹᵒᵖ)

/-- The comparison is linear on 2-morphisms. -/
theorem completion_map₂_add_smul {P Q : SeparableMonad (MonoidalSingleObj B)} {F G : P ⟶ Q}
    (η θ ζ : F ⟶ G) (c : k)
    (h : (ζ.hom : (F.X : B) ⟶ G.X) = (η.hom : (F.X : B) ⟶ G.X) + c • θ.hom) :
    (completion k B).map₂ ζ = (completion k B).map₂ η + c • (completion k B).map₂ θ :=
  leftModMap₂_add_smul k (doubleMop.map₂ η) (doubleMop.map₂ θ) (doubleMop.map₂ ζ) c
    (congrArg Quiver.Hom.mop h)

/-- The comparison is an equivalence. -/
theorem completion_isEquivalence [IsAlgClosed k] [CharZero k] :
    (completion k B).IsEquivalence := by
  refine Pseudofunctor.IsBiequivalence.isEquivalence _ ⟨fun M => ?_, fun P Q => ?_⟩
  · obtain ⟨Q, hQ⟩ := exists_leftModObj_equivalence k M
    obtain ⟨P, rfl⟩ := exists_doubleMopObj_eq Q
    exact ⟨P, hQ⟩
  · exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (doubleMop_mapFunctor_isEquivalence P Q)
      (leftModPseudofunctor_mapFunctor_isEquivalence k (doubleMopObj P) (doubleMopObj Q))

end HigherFusion.Suspension

end
