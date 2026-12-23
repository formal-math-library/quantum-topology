/-
The categories of 1-morphisms of the dual of a module with a free retraction.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.HomCategory

/-!
# Hom categories of the dual

For a finite semisimple module 2-category with a free retraction the 2-category of linear module
endofunctors is linear and has finite semisimple categories of 1-morphisms.

* `HigherFusion.Reduction.FreeRetraction.isFiniteSemisimple_linearEnd_hom`: the hom categories.
* `HigherFusion.Reduction.FreeRetraction.locallyLinear_linearEnd`: the dual is linear.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction.FreeRetraction

open ModuleTwoFunctor

variable {k : Type w} [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M] {A : ModuleTwoCategory MC M} [A.IsLinear k]

/-- Forgetting that the functors are linear, on a category of 1-morphisms. -/
noncomputable def homEquivalence (F G : LinearModuleEnd k A) : (F ⟶ G) ≌ (F.1 ⟶ G.1) :=
  CategoryTheory.Equivalence.mk
    { obj := fun θ => θ.hom, map := fun Γ => Γ.hom }
    { obj := fun θ => InducedBicategory.mkHom θ, map := fun Γ => InducedBicategory.mkHom₂ Γ }
    (NatIso.ofComponents (fun θ => InducedBicategory.isoMk (Iso.refl θ.hom))
      fun _ => InducedBicategory.hom₂_ext ((Category.comp_id _).trans (Category.id_comp _).symm))
    (NatIso.ofComponents fun θ => Iso.refl θ)

variable (R : FreeRetraction k A) (hM : ∀ a b : M, Linear.IsFiniteSemisimple k (a ⟶ b))

include R hM in
/-- **The categories of 1-morphisms of the dual are finite semisimple.** -/
theorem isFiniteSemisimple_linearEnd_hom (F G : LinearModuleEnd k A) :
    Linear.IsFiniteSemisimple k (F ⟶ G) := by
  let := homPreadditive k A A F.1 G.1
  let := homLinear k A A F.1 G.1
  have h := R.isFiniteSemisimple_hom F.1 G.1 hM
  let e := homEquivalence F G
  have : e.functor.Additive := { map_add := rfl }
  have : e.functor.Linear k := { map_smul := fun _ _ => rfl }
  have : HasFiniteBiproducts (F.1 ⟶ G.1) := by have := h.1; infer_instance
  have : IsIdempotentComplete (F.1 ⟶ G.1) := by have := h.1; infer_instance
  have : IsIdempotentComplete (F ⟶ G) :=
    (Idempotents.isIdempotentComplete_iff_of_equivalence e).2 inferInstance
  have : HasFiniteProducts (F ⟶ G) :=
    ⟨fun n => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  have := HasFiniteBiproducts.of_hasFiniteProducts (C := F ⟶ G)
  exact Linear.IsFiniteSemisimple.of_fullyFaithful e.functor h

include R hM in
/-- **The dual is a linear 2-category.** -/
theorem locallyLinear_linearEnd : LocallyLinear k (LinearModuleEnd k A) where
  homFinite F G := ⟨(R.isFiniteSemisimple_linearEnd_hom hM F G).2.1⟩
  whiskerLeft_add _ _ _ _ _ := InducedBicategory.hom₂_ext <| modification_ext fun _ =>
    LocallyLinear.whiskerLeft_add (k := k) _ _ _
  whiskerLeft_smul _ _ _ _ _ := InducedBicategory.hom₂_ext <| modification_ext fun _ =>
    LocallyLinear.whiskerLeft_smul (k := k) _ _ _
  add_whiskerRight _ _ _ := InducedBicategory.hom₂_ext <| modification_ext fun _ =>
    LocallyLinear.add_whiskerRight (k := k) _ _ _
  smul_whiskerRight _ _ _ := InducedBicategory.hom₂_ext <| modification_ext fun _ =>
    LocallyLinear.smul_whiskerRight (k := k) _ _ _

end HigherFusion.Reduction.FreeRetraction
