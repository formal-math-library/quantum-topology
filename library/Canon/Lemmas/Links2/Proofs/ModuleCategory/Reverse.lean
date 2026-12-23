import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Reverse
import Canon.Lemmas.Links2.Proofs.ModuleCategory.BimoduleTwist
import Canon.Published2.ModuleCategory.BimoduleFlip

/-!
# Reversed bimodule categories

The proofs reverse a bimodule category between tensor categories: its two actions change sides, and
the tensor categories are replaced by their multiplication opposites. Officially this is the flip,
over the monoidal opposites. The two are the same along the functors from the multiplication
opposites to the monoidal opposites that are the identity on objects and on morphisms.

## Main statements

* `Published2.Links.BimoduleFlip.bimoduleStructure_reverse`: bimodule categories.
* `Published2.Links.BimoduleFlip.reverseHom_eq`: bimodule functors.
-/

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability.TensBridge
open scoped MonoidalLeftAction MonoidalRightAction

universe u

namespace Published2.Links.BimoduleFlip

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  MonoidalRightAction.monoidalOppositeRightAction

variable {k : Type u} [Field k]

/-- The functor from the multiplication opposite of a tensor category to the monoidal opposite that
is the identity on objects and on morphisms. -/
abbrev toMop (C : TensCat k) : C.mulOpposite.carrier ⥤ C.carrierᴹᵒᵖ :=
  mopFunctor C.carrier

local instance (C : TensCat k) : (toMop C).Monoidal :=
  PrTensorLemmas.mopFunctorMonoidal C.carrier

section Actions

variable (C : TensCat k) (M : Type (u + 1)) [Category.{u} M]

/-- A right action moved to the left is the official left action of the monoidal opposite. -/
theorem reverseLeftAction_eq [MonoidalRightAction C.carrier M] :
    reverseLeftAction C M = Published2.BimoduleTwist.restrictLeft (toMop C) M := by
  rw [← BimoduleTwist.restrictLeftAction_eq]
  unfold reverseLeftAction Canon.restrictLeftAction
  congr 2
  · funext (c : C.carrier) (c' : C.carrier) m
    refine Iso.ext ?_
    change _ = m ⊴ᵣ 𝟙 (c' ⊗ c) ≫ (αᵣ m c' c).hom
    rw [MonoidalRightAction.actionHomRight_id, Category.id_comp]
  · funext m
    refine Iso.ext ?_
    change _ = m ⊴ᵣ 𝟙 (𝟙_ C.carrier) ≫ (ρᵣ m).hom
    rw [MonoidalRightAction.actionHomRight_id, Category.id_comp]

/-- A left action moved to the right is the official right action of the monoidal opposite. -/
theorem reverseRightAction_eq [MonoidalLeftAction C.carrier M] :
    reverseRightAction C M = Published2.BimoduleTwist.restrictRight (toMop C) M := by
  rw [← BimoduleTwist.restrictRightAction_eq]
  unfold reverseRightAction Canon.restrictRightAction
  congr 2
  · funext m (c : C.carrier) (c' : C.carrier)
    refine Iso.ext ?_
    change _ = 𝟙 (c' ⊗ c) ⊵ₗ m ≫ (αₗ c' c m).hom
    rw [MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
  · funext m
    refine Iso.ext ?_
    change _ = 𝟙 (𝟙_ C.carrier) ⊵ₗ m ≫ (λₗ m).hom
    rw [MonoidalLeftAction.id_actionHomLeft, Category.id_comp]

end Actions

variable {A B : TensCat k}

/-- The official flip of a bimodule category between tensor categories: its two actions and its
middle associator. -/
def flipStructure (M : BimodCatB A B) :
    TensorCat.BimoduleStructure B.carrierᴹᵒᵖ A.carrierᴹᵒᵖ M.carrier :=
  letI := Published3.flipBoth A.carrier B.carrier M.carrier
  { middle := TensorCat.BimoduleCategory.middleAssocIso
    middle_hom_naturality := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality
    pentagon_left := TensorCat.BimoduleCategory.pentagon_left
    pentagon_right := TensorCat.BimoduleCategory.pentagon_right }

/-- The **reversed bimodule category** is the official flip, for every bimodule category between
tensor categories: the same category with the same actions and the same middle associator. -/
theorem bimoduleStructure_reverse (M : BimodCatB A B) :
    BimoduleTwist.bimoduleStructure (reverse M) = Published2.BimoduleTwist.twistLeft (toMop B)
      (Published2.BimoduleTwist.twistRight (toMop A) (flipStructure M)) := by
  have h := reverseLeftAction_eq B M.carrier
  have h' := reverseRightAction_eq A M.carrier
  unfold BimoduleTwist.bimoduleStructure Published2.BimoduleTwist.twistLeft
    Published2.BimoduleTwist.twistRight
  congr 1
  all_goals exact proof_irrel_heq _ _

attribute [local instance] Published3.flipBoth in
/-- The **reversed bimodule functor** is the official flip: the same functor with the same
isomorphisms for the two actions. -/
theorem reverseHom_eq {M N : BimodCatB A B} (G : M ⟶ N) :
    let F := (reverseHom G).toBimoduleFunctor
    let F' := Published2.BimoduleFlip.bimoduleFunctor G.toBimoduleFunctor
    F.toFunctor = F'.toFunctor ∧
      (∀ (b : B.carrier) m, F.leftLinear.μₗ b m = F'.leftLinear.μₗ (.mop b) m) ∧
      ∀ m (a : A.carrier), F.rightLinear.μᵣ m a = F'.rightLinear.μᵣ m (.mop a) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end Published2.Links.BimoduleFlip
