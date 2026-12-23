/-
The factorisation of the inclusion through the completion, as an equivalence of homomorphisms.
-/
import Canon.Lemmas.HigherFusion.Suspension.Completion
import Canon.Lemmas.HigherFusion.Suspension.InclusionCompletion

/-!
# The inclusion is equivalent to the completed inclusion

The comparison of the inclusion of a delooping with the inclusion into the completion followed
by the comparison with module categories is an equivalence of homomorphisms of bicategories.

## Main definitions

* `HigherFusion.Suspension.completionEquiv`: the equivalence.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory MonoidalOpposite Bicategory

open scoped MonObj MonoidalRightAction Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace HigherFusion.Suspension

open SeparableMonad CategoryTheory.SemisimpleModuleCat Functor.LaxRightLinear

/-- A transformation to a composite of three homomorphisms, bracketed the other way. -/
def reassocTrans {B₀ B₁ B₂ B₃ : Type*} [Bicategory B₀] [Bicategory B₁] [Bicategory B₂]
    [Bicategory B₃] {X : B₀ ⥤ᵖ B₃} {F : B₀ ⥤ᵖ B₁} {G : B₁ ⥤ᵖ B₂} {H : B₂ ⥤ᵖ B₃}
    (t : X ⟶ (F.comp G).comp H) : X ⟶ F.comp (G.comp H) where
  app a := t.app a
  naturality f := t.naturality f
  naturality_naturality f := t.naturality_naturality f
  naturality_id a := by
    simpa [Pseudofunctor.comp] using t.naturality_id a
  naturality_comp f g := by
    simpa [Pseudofunctor.comp] using t.naturality_comp f g

variable (k : Type w) [Field k] {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C]
  [Preadditive Cᴹᵒᵖ] [Linear k Cᴹᵒᵖ] [MonoidalPreadditive Cᴹᵒᵖ] [MonoidalLinear k Cᴹᵒᵖ]
  [TensorCat.IsMultifusion k Cᴹᵒᵖ]

/-- The module functor forgetting the action of the trivial algebra. -/
def trivialForget : leftModObj k (trivialMonad C) ⟶ TensorCat.Suspension.regular k Cᴹᵒᵖ :=
  homMk
    { obj := fun X => X.X, map := fun f => f.hom }
    (fun X c => Iso.refl (X.X ⊗ c))
    (fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun X c c' => by
      change 𝟙 (X.X ⊗ (c ⊗ c')) ≫ (α_ X.X c c').inv =
        (α_ X.X c c').inv ≫ 𝟙 _ ≫ 𝟙 (X.X ⊗ c) ▷ c'
      simp)
    (fun X => Category.id_comp (ρ_ X.X).hom)
    (fun _ _ _ => rfl)

variable [IsIdempotentComplete Cᴹᵒᵖ] [HasCoequalizers Cᴹᵒᵖ]
  [∀ X : Cᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Cᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

omit [Preadditive Cᴹᵒᵖ] [MonoidalPreadditive Cᴹᵒᵖ] [IsIdempotentComplete Cᴹᵒᵖ]
    [HasCoequalizers Cᴹᵒᵖ]
  [∀ X : Cᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Cᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- A module over the trivial algebra has the trivial action. -/
theorem smul_trivialMonad (X : CategoryTheory.Mod Cᴹᵒᵖ (trivialMonad C).algebra.X) :
    γ[(trivialMonad C).algebra.X, X.X] = (λ_ X.X).hom := by
  have h := ModObj.one_smul (M := (trivialMonad C).algebra.X) X.X
  change 𝟙 (𝟙_ Cᴹᵒᵖ) ▷ X.X ≫ γ[(trivialMonad C).algebra.X, X.X] = (λ_ X.X).hom at h
  rwa [MonoidalCategory.id_whiskerRight, Category.id_comp] at h

omit [IsIdempotentComplete Cᴹᵒᵖ] [HasCoequalizers Cᴹᵒᵖ]
  [∀ X : Cᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Cᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The equivalence with the modules over the trivial algebra is one of module categories. -/
theorem isEquivalence_trivialModules :
    Bicategory.IsEquivalence (trivialModules (C := C) k) := by
  refine ⟨trivialForget k, ⟨?_⟩, ⟨?_⟩⟩
  · exact TensorCat.Suspension.homIsoMk
      (NatIso.ofComponents (fun a => Iso.refl a)
        fun f => (Category.comp_id _).trans (Category.id_comp _).symm)
      fun (m : Cᴹᵒᵖ) c => by
        change 𝟙 (m ⊗ c) ≫ (𝟙 (m ⊗ c) ≫ 𝟙 _) = 𝟙 (m ⊗ c) ≫ 𝟙 m ▷ c
        simp
  · exact TensorCat.Suspension.homIsoMk
      (NatIso.ofComponents
        (fun X => modIso (Iso.refl X.X) (by
          change (λ_ X.X).hom ≫ 𝟙 _ = 𝟙_ Cᴹᵒᵖ ◁ 𝟙 _ ≫ γ[(trivialMonad C).algebra.X, X.X]
          rw [smul_trivialMonad]
          simp))
        fun f => Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))
      fun X c => Mod.hom_ext _ _ (by
        change 𝟙 (X.X ⊗ c) ≫ 𝟙 _ = (𝟙 (X.X ⊗ c) ≫ 𝟙 _) ≫ 𝟙 X.X ▷ c
        simp)

section Equivalence

attribute [local instance] TensorCat.mopPreadditive TensorCat.mopLinear
  TensorCat.mopMonoidalPreadditive TensorCat.mopMonoidalLinear

variable (B : Type (max u v)) [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear k B]
  [∀ a b : MonoidalSingleObj B, IsIdempotentComplete (a ⟶ b)]
  [TensorCat.IsMultifusion k Bᴹᵒᵖ] [IsIdempotentComplete Bᴹᵒᵖ]
  [∀ a b : MonoidalSingleObj Bᴹᵒᵖᴹᵒᵖ, IsIdempotentComplete (a ⟶ b)]
  [HasCoequalizers Bᴹᵒᵖ] [∀ X : Bᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Bᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The inclusion, then the comparison of the completion, is the completed inclusion. -/
def inclusionCompletionTrans :
    inclusion k B ⟶ (IdempotentCompletion.inclusion (MonoidalSingleObj B)).comp
      (completion k B) :=
  reassocTrans (inclusionTrans k B)

/-- The comparison is an equivalence of homomorphisms. -/
theorem isEquivalence_inclusionCompletionTrans :
    Bicategory.IsEquivalence (inclusionCompletionTrans k B) :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun _ => isEquivalence_trivialModules k

/-- **The inclusion is the inclusion into the completion followed by the comparison with module
categories**, up to an equivalence of homomorphisms. -/
def completionEquiv :
    Bicategory.Equivalence (inclusion k B)
      ((IdempotentCompletion.inclusion (MonoidalSingleObj B)).comp (completion k B)) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (isEquivalence_inclusionCompletionTrans k B).choose_spec.1.some
    (isEquivalence_inclusionCompletionTrans k B).choose_spec.2.some

end Equivalence

end HigherFusion.Suspension

end
