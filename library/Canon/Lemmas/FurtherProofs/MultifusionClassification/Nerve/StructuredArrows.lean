/-
Quillen's Theorem A for functors between large categories.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.TheoremA
import Canon.Lemmas.SSet.NerveOppositeCategory

/-!
# Functors with contractible comma categories

A functor `F` is a weak equivalence of nerves if the categories of morphisms from any object to
values of `F` are contractible by natural transformations.

## Main results

* `FurtherProofs.MultifusionClassification.isWeakEquivalence_nerveMap_of_structuredArrow`
-/

universe u v

open CategoryTheory Opposite HigherCat FoundationalLemmas.Cofinal

namespace FurtherProofs.MultifusionClassification

/-- Contractions of the opposite category. -/
theorem Contracts.op {A : Type*} [Category* A] (h : Contracts A) : Contracts Aᵒᵖ := by
  obtain ⟨r, h⟩ := h
  refine ⟨.op r, ?_⟩
  have key : ∀ F : A ⥤ A, Zigzag (𝟭 A) F → Zigzag (𝟭 Aᵒᵖ) F.op := by
    intro F h
    induction h with
    | refl => exact .of_hom { app := fun _ => 𝟙 _ }
    | tail _ h' ih =>
      refine ih.trans ?_
      rcases h' with ⟨⟨α⟩⟩ | ⟨⟨α⟩⟩
      · exact .of_inv (NatTrans.op α)
      · exact .of_hom (NatTrans.op α)
  exact (key _ h).trans (.of_hom { app := fun _ => 𝟙 _ })

/-- Theorem A for small categories, with the morphisms to values of the functor. -/
theorem isWeakEquivalence_nerveMap_of_structuredArrow_small {C D : Type u} [SmallCategory C]
    [SmallCategory D] (F : C ⥤ D) (h : ∀ X, Contracts (StructuredArrow X F)) :
    IsWeakEquivalence (nerveMap F) := by
  have h₁ : IsWeakEquivalence (SSet.opFunctor.map (nerveMap F.op)) :=
    isWeakEquivalence_of_isCofinal (isRightCofinal_nerveMap_of_isWeakEquivalence F.op fun X =>
      ((h X.unop).op.of_equivalence
        (structuredArrowOpEquivalence F X.unop)).isWeakEquivalence_from_nerve)
  have h₂ : IsWeakEquivalence (nerveMap F.op.op) := by
    refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso
      (SSet.nerveOppositeIso Dᵒᵖ).hom) ?_
    exact (isWeakEquivalence_of_isIso (SSet.nerveOppositeIso Cᵒᵖ).hom).comp h₁
  have h₃ (C : Type u) [SmallCategory C] : IsWeakEquivalence (nerveMap (opOp C)) :=
    have : (opOp C).IsEquivalence := (opOpEquivalence C).isEquivalence_inverse
    isWeakEquivalence_nerveMap_of_isEquivalence (opOp C)
  exact .of_comp_right (h₃ D) ((h₃ C).comp h₂)

/-- **Theorem A** for large categories, with the morphisms to values of the functor. -/
theorem isWeakEquivalence_nerveMap_of_structuredArrow {C D : Type (max u v)} [Category.{v} C]
    [Category.{v} D] (F : C ⥤ D) (h : ∀ X, Contracts (StructuredArrow X F)) :
    IsWeakEquivalence (nerveMap F) := by
  let e (C : Type (max u v)) [Category.{v} C] : nerve C ≅ nerve (AsSmall.{u} C) :=
    { hom := { app := fun n => ↾fun x => (x ⋙ AsSmall.up : ComposableArrows _ n.unop.len)
               naturality := fun _ _ _ => rfl }
      inv := { app := fun n => ↾fun x => (x ⋙ AsSmall.down : ComposableArrows _ n.unop.len)
               naturality := fun _ _ _ => rfl } }
  let F' : AsSmall.{u} C ⥤ AsSmall.{u} D := AsSmall.down ⋙ F ⋙ AsSmall.up
  have h' : IsWeakEquivalence (nerveMap F') :=
    isWeakEquivalence_nerveMap_of_structuredArrow_small F' fun X => by
      have : (AsSmall.down : AsSmall.{u} C ⥤ C).IsEquivalence := AsSmall.equiv.isEquivalence_inverse
      have : (AsSmall.up : D ⥤ AsSmall.{u} D).IsEquivalence := AsSmall.equiv.isEquivalence_functor
      exact ((h (AsSmall.down.obj X)).of_equivalence
        (StructuredArrow.post _ F (AsSmall.up : D ⥤ AsSmall.{u} D)).asEquivalence).of_equivalence
          (StructuredArrow.pre X (AsSmall.down : AsSmall.{u} C ⥤ C)
            (F ⋙ AsSmall.up)).asEquivalence.symm
  exact .of_comp_right (@isWeakEquivalence_of_isIso _ _ (e D).hom (e D).isIso_hom)
    (show IsWeakEquivalence ((e C).hom ≫ nerveMap F') from
      (@isWeakEquivalence_of_isIso _ _ (e C).hom (e C).isIso_hom).comp h')

end FurtherProofs.MultifusionClassification
