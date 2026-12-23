import Canon.Lemmas.DrinfeldCenter.GradingOfCharacter
import Canon.Published.TensorCategory.CentralUnit

/-!
# Tensor automorphisms of the identity functor: twists and gradings

An object of the Drinfeld centre over the unit object twists every object of the category. These
twists are the components of a tensor automorphism of the identity functor.

The grading `TensorCat.Grading.ofTwist` belongs to a natural family of endomorphisms, compatible
with tensor products, and to an injective character of a group through which the family acts on the
simple objects. Such a family is a tensor automorphism of the identity functor, and the grading is
that of `Published.TensorCategory.identityAutGrading`, with the degrees replaced by the values of
the character.

## Main results

* `Published.Links.IdentityAut.unitTwist_eq`: the twists agree.
* `Published.Links.IdentityAut.existsUnique_identityAut`: the family is a tensor automorphism.
* `Published.Links.IdentityAut.ofTwist_component`: the gradings agree.
* `Published.Links.IdentityAut.isZero_of_component`: the other degrees have zero objects only.
* `Published.Links.IdentityAut.identityAutGrading_eq`: every grading of a tensor automorphism is one
  of a twist, for the group of units of the field.
-/

namespace Published.Links.IdentityAut

open CategoryTheory Limits MonoidalCategory TensorCat TensorCategory

universe w' w v u

/-- **The twists agree.** The endomorphism `TensorCat.DrinfeldCenter.unitTwist` of an object `U` is
the component at `U` of the tensor automorphism `Published.TensorCategory.centralUnitAut`. -/
theorem unitTwist_eq {C : Type u} [Category.{v} C] [MonoidalCategory C] (Z : DrinfeldCenter C)
    (e : (DrinfeldCenter.forget C).obj Z ≅ 𝟙_ C) (U : C) :
    DrinfeldCenter.unitTwist Z e U = (identityAutApp (centralUnitAut Z e) U).hom :=
  rfl

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsLocallyFinite k C]
  [IsSemisimple C] {G : Type w'} [Group G]

section Twist

variable {χ : G →* k} (hχ : Function.Injective χ) {T : ∀ U : C, U ⟶ U}
  (hnat : ∀ {U V : C} (f : U ⟶ V), T U ≫ f = f ≫ T V)
  (htens : ∀ U V : C, T (U ⊗ V) = T U ▷ V ≫ U ◁ T V)
  (hsimple : ∀ X : C, Simple X → ∃ j : G, T X = χ j • 𝟙 X)

include hχ hnat htens hsimple in
/-- A natural family of endomorphisms which is compatible with tensor products and acts on the
simple objects by the values of an injective character consists of the components of exactly one
tensor automorphism of the identity functor. -/
theorem existsUnique_identityAut :
    ∃! ψ : Aut (LaxMonoidalFunctor.of (𝟭 C)), ∀ X, (identityAutApp ψ X).hom = T X := by
  let γ := Grading.ofTwist k χ hχ T hnat htens hsimple
  have h : ∀ X, characterEnd γ χ.toHomUnits X = T X := fun X =>
    hom_ext_of_component γ fun a P p hP => by
      rw [comp_characterEnd γ _ p hP, ← hnat, show T P = χ a • 𝟙 P from hP, Linear.smul_comp,
        Category.id_comp]
      rfl
  exact ⟨characterAut γ χ.toHomUnits, h,
    fun φ hφ => identityAut_ext fun X => (hφ X).trans (h X).symm⟩

/-- **The gradings agree.** For a tensor automorphism `ψ` of the identity functor with the
components `T X`, the objects of degree `j` in the grading `TensorCat.Grading.ofTwist` are those of
degree `χ j` in the grading `Published.TensorCategory.identityAutGrading`. -/
theorem ofTwist_component {ψ : Aut (LaxMonoidalFunctor.of (𝟭 C))}
    (hψ : ∀ X : C, Simple X → ∃ a : kˣ, (identityAutApp ψ X).hom = (a : k) • 𝟙 X)
    (hT : ∀ X, (identityAutApp ψ X).hom = T X) (j : G) :
    (Grading.ofTwist k χ hχ T hnat htens hsimple).component j =
      (identityAutGrading ψ hψ).component (χ.toHomUnits j) := by
  obtain rfl : (fun X => (identityAutApp ψ X).hom) = T := funext hT
  rfl

include hχ hnat htens hsimple in
/-- In the degrees which are not values of the character, the grading
`Published.TensorCategory.identityAutGrading` has zero objects only. -/
theorem isZero_of_component {ψ : Aut (LaxMonoidalFunctor.of (𝟭 C))}
    (hψ : ∀ X : C, Simple X → ∃ a : kˣ, (identityAutApp ψ X).hom = (a : k) • 𝟙 X)
    (hT : ∀ X, (identityAutApp ψ X).hom = T X) {a : kˣ} (ha : ∀ j, χ.toHomUnits j ≠ a) {X : C}
    (hX : (identityAutGrading ψ hψ).component a X) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  refine hom_ext_of_component (Grading.ofTwist k χ hχ T hnat htens hsimple) fun j P p hP => ?_
  rw [ofTwist_component hχ hnat htens hsimple hψ hT] at hP
  rw [(identityAutGrading ψ hψ).eq_zero_of_ne (ha j) hP hX p, zero_comp, zero_comp]

end Twist

/-- The grading `Published.TensorCategory.identityAutGrading` of a tensor automorphism of the
identity functor is the grading `TensorCat.Grading.ofTwist` of its components, for the inclusion of
the group of units in the field. -/
theorem identityAutGrading_eq (ψ : Aut (LaxMonoidalFunctor.of (𝟭 C)))
    (hψ : ∀ X : C, Simple X → ∃ a : kˣ, (identityAutApp ψ X).hom = (a : k) • 𝟙 X) :
    identityAutGrading ψ hψ = Grading.ofTwist k (Units.coeHom k) Units.val_injective
      (fun X => (identityAutApp ψ X).hom) (fun f => (identityAutApp_naturality ψ f).symm)
      (fun U V => by rw [identityAutApp_tensor, tensorHom_def]) hψ :=
  rfl

end Published.Links.IdentityAut
