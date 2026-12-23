import Canon.Lemmas.CategoryTheory.GradedObjectSingle
import Canon.Lemmas.CategoryTheory.SplitMonoGraded
import Canon.Lemmas.Comodule.GradedEquivalence
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ForgetAdjoint

/-!
# The weight functors of comodules over a monoid algebra

Taking the vectors of one weight is an exact functor with an exact right adjoint from comodules
over `k[X]` to comodules over `k`, and all weights together give an equivalence with the product.
Monomorphisms of these comodules split.

## Main results

* `Comod.splitMonoCategory_monoidAlgebra`, `Comod.splitMonoCategory_ground`
* `Comod.exists_weightFunctor`
-/

open CategoryTheory Limits

universe u

noncomputable section

namespace Comod

variable (k : Type u) [Field k]

/-- Monomorphisms of comodules over the ground field split. -/
theorem splitMonoCategory_ground : SplitMonoCategory (Comod.{u, u, u} k k) :=
  have := ModuleCat.splitMonoCategory.{u, u} k
  Functor.splitMonoCategoryImpOfIsEquivalence (forget k k).asEquivalence.inverse

variable (X : Type) [AddCommMonoid X]

/-- Monomorphisms of comodules over a monoid algebra split. -/
theorem splitMonoCategory_monoidAlgebra :
    SplitMonoCategory (Comod.{u, u, u} k (AddMonoidAlgebra k X)) :=
  have := ModuleCat.splitMonoCategory.{u, u} k
  have := splitMonoCategory_gradedObject (C := ModuleCat.{u} k) X
  have : (toGraded.{u, 0, u} k X).IsEquivalence := isEquivalence_toGraded.{u, 0, u}
  Functor.splitMonoCategoryImpOfIsEquivalence (toGraded.{u, 0, u} k X).asEquivalence.inverse

/-- The weight functors are exact, have exact right adjoints and are jointly an equivalence. -/
theorem exists_weightFunctor :
    ∃ w : X → (Comod.{u, u, u} k (AddMonoidAlgebra k X) ⥤ Comod.{u, u, u} k k),
      (Functor.pi' w).IsEquivalence ∧
        ∀ χ, Nonempty (w χ ⋙ forget k k ≅ toGraded.{u, 0, u} k X ⋙ GradedObject.eval χ) ∧
          (w χ).Additive ∧ PreservesFiniteLimits (w χ) ∧ PreservesFiniteColimits (w χ) ∧
          ∃ r, Nonempty (w χ ⊣ r) ∧ PreservesFiniteLimits r ∧ PreservesFiniteColimits r := by
  classical
  have : (toGraded.{u, 0, u} k X).IsEquivalence := isEquivalence_toGraded.{u, 0, u}
  let E := (toGraded.{u, 0, u} k X).asEquivalence
  let G := (forget k k).asEquivalence
  let w := fun χ : X => E.functor ⋙ GradedObject.eval χ ⋙ G.inverse
  let P : GradedObject X (ModuleCat.{u} k) ⥤ (X → Comod.{u, u, u} k k) :=
    Functor.pi fun _ : X => G.inverse
  have : P.IsEquivalence :=
    { faithful := ⟨fun h => funext fun χ => G.inverse.map_injective (congrFun h χ)⟩
      full := ⟨fun g => ⟨fun χ => G.inverse.preimage (g χ),
        funext fun χ => G.inverse.map_preimage (g χ)⟩⟩
      essSurj := ⟨fun Y => ⟨fun χ => G.functor.obj (Y χ),
        ⟨Pi.isoMk fun χ => (G.unitIso.app (Y χ)).symm⟩⟩⟩ }
  refine ⟨w, ?_, fun χ => ⟨⟨?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · exact inferInstanceAs (E.functor ⋙ P).IsEquivalence
  · exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft E.functor
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ G.counitIso ≪≫
        Functor.rightUnitor _)
  all_goals obtain ⟨a⟩ := GradedObject.nonempty_eval_adj_single (C := ModuleCat.{u} k) χ
  all_goals obtain ⟨b⟩ := GradedObject.nonempty_single_adj_eval (C := ModuleCat.{u} k) χ
  all_goals let l := E.toAdjunction.comp (a.comp G.symm.toAdjunction)
  all_goals let l' := (G.toAdjunction.comp b).comp E.symm.toAdjunction
  · have : PreservesLimitsOfSize.{0, 0} (w χ) := l'.rightAdjoint_preservesLimits
    have := Functor.preservesZeroMorphisms_of_map_zero_object
      ((w χ).mapZeroObject)
    exact Functor.additive_of_preserves_binary_products (w χ)
  · have : PreservesLimitsOfSize.{0, 0} (w χ) := l'.rightAdjoint_preservesLimits
    exact PreservesLimitsOfSize.preservesFiniteLimits _
  · have : PreservesColimitsOfSize.{0, 0} (w χ) := l.leftAdjoint_preservesColimits
    exact PreservesColimitsOfSize.preservesFiniteColimits _
  · refine ⟨_, ⟨l⟩, ?_, ?_⟩
    · have : PreservesLimitsOfSize.{0, 0} _ := l.rightAdjoint_preservesLimits
      exact PreservesLimitsOfSize.preservesFiniteLimits _
    · have : PreservesColimitsOfSize.{0, 0}
          ((G.symm.inverse ⋙ GradedObject.single χ) ⋙ E.inverse) :=
        l'.leftAdjoint_preservesColimits
      exact PreservesColimitsOfSize.preservesFiniteColimits _

end Comod

end
