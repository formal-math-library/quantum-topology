/-
Quillen's Theorem A for functors to groupoids whose slices are contractible.
-/
import Canon.HigherCat.EquivariantWeakEquivalence
import Canon.HigherFusion.FusionTwo.Classification.Superspace
import Canon.Lemmas.FoundationalLemmas.Cofinal.ContractibleCommas
import Canon.Lemmas.FoundationalLemmas.Cofinal.WeakEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.FreeModel
import Mathlib.CategoryTheory.Category.ULift

/-!
# Functors to groupoids with contractible slices

A functor to a groupoid whose slices are contractible by natural transformations is a weak
equivalence of nerves, by Quillen's Theorem A. If it carries one involution to another it is a weak
equivalence of superspaces.

## Main results

* `FurtherProofs.MultifusionClassification.Contracts.of_equivalence`
* `FurtherProofs.MultifusionClassification.isWeakEquivalence_nerveMap_of_contracts`
* `FurtherProofs.MultifusionClassification.isEquivariantWeakEquivalence_superspaceMap`
-/

universe w v v₁ v₂ u₁ u₂ u

open CategoryTheory MonoidalCategory HigherFusion Simplicial Opposite HigherCat
  FoundationalLemmas.Cofinal

namespace FurtherProofs.MultifusionClassification

/-- Contractions are carried along equivalences of categories. -/
theorem Contracts.of_equivalence {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    (e : A ≌ B) (h : Contracts A) : Contracts B := by
  obtain ⟨r, h⟩ := h
  have h' := zigzag_obj_of_zigzag ((Functor.whiskeringRight B A B).obj e.functor)
    (zigzag_obj_of_zigzag ((Functor.whiskeringLeft B A A).obj e.inverse) h)
  exact ⟨e.functor.obj r, .trans (Zigzag.of_hom e.counitInv)
    (h'.trans (Zigzag.of_hom { app := fun _ => 𝟙 _ }))⟩

/-- The nerve of a category that is contractible by natural transformations is contractible. -/
theorem Contracts.isWeakEquivalence_from_nerve {R : Type u} [SmallCategory R] (h : Contracts R) :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (nerve R)) := by
  have key (F : R ⥤ R) (h : Zigzag (𝟭 R) F) :
      HomotopyClass.mk (nerveMap (𝟭 R)) = HomotopyClass.mk (nerveMap F) := by
    induction h with
    | refl => rfl
    | tail _ h' ih =>
      refine ih.trans ?_
      rcases h' with ⟨⟨α⟩⟩ | ⟨⟨α⟩⟩
      · exact homotopyClass_nerveMap_eq α
      · exact (homotopyClass_nerveMap_eq α).symm
  obtain ⟨r, h⟩ := h
  exact isWeakEquivalence_of_homotopyInverse _ (SSet.const (nerveEquiv.symm r)) (key _ h).symm
    (congrArg _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- **Theorem A for groupoids.** A functor to a groupoid whose slices are contractible by natural
transformations is a weak equivalence of nerves. -/
theorem isWeakEquivalence_nerveMap_of_contracts {C D : Type u} [SmallCategory C] [SmallCategory D]
    [IsGroupoid D] (Ψ : C ⥤ D) (h : ∀ y, Contracts (CostructuredArrow Ψ y)) :
    IsWeakEquivalence (nerveMap Ψ) :=
  have : SSet.KanComplex (nerve D) := @kanComplex_nerve_of_groupoid D Groupoid.ofIsGroupoid
  isWeakEquivalence_of_isCofinal (isLeftCofinal_of_isRightCofinal
    (isRightCofinal_nerveMap_of_isWeakEquivalence Ψ fun y => (h y).isWeakEquivalence_from_nerve))

/-- A functor to a small category that carries one involution to another, as a map of
superspaces. -/
noncomputable def superspaceMap {C D : Type (max w v)} [Category.{v} C] [SmallCategory D]
    {θ : IdInvolution C} {η : IdInvolution D} (F : C ⥤ D)
    (h : ∀ X, F.map (θ.app X) = η.app (F.obj X)) : θ.superspace ⟶ η.superspace where
  hom := { app := fun n => ↾fun x => (x ⋙ F : ComposableArrows D n.unop.len)
           naturality := fun _ _ _ => rfl }
  isModHom := ⟨by
    ext n x
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => by
      have hp (z : Parity.{max w v}) (X : C) : F.map (θ.pow z X) = η.pow z (F.obj X) := by
        unfold IdInvolution.pow
        split <;> simp [h]
      exact ((F.map_comp _ _).trans (congrArg (_ ≫ ·) (hp _ _))).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

/-- A functor to a groupoid with contractible slices is a weak equivalence of superspaces. -/
theorem isEquivariantWeakEquivalence_superspaceMap {C D : Type (max w v)} [Category.{v} C]
    [SmallCategory D] [IsGroupoid D] {θ : IdInvolution C} {η : IdInvolution D} (F : C ⥤ D)
    (h : ∀ X, F.map (θ.app X) = η.app (F.obj X)) (hF : ∀ y, Contracts (CostructuredArrow F y)) :
    IsEquivariantWeakEquivalence (superspaceMap (θ := θ) (η := η) F h) := by
  let e : nerve C ≅ nerve (AsSmall.{w} C) :=
    { hom := { app := fun n => ↾fun x => (x ⋙ AsSmall.up : ComposableArrows _ n.unop.len)
               naturality := fun _ _ _ => rfl }
      inv := { app := fun n => ↾fun x => (x ⋙ AsSmall.down : ComposableArrows _ n.unop.len)
               naturality := fun _ _ _ => rfl } }
  have : (AsSmall.down : AsSmall.{w} C ⥤ C).IsEquivalence := AsSmall.equiv.isEquivalence_inverse
  exact (@isWeakEquivalence_of_isIso _ _ e.hom e.isIso_hom).comp
    (isWeakEquivalence_nerveMap_of_contracts (AsSmall.down ⋙ F) fun y =>
      (hF y).of_equivalence (CostructuredArrow.pre AsSmall.down F y).asEquivalence.symm)

end FurtherProofs.MultifusionClassification
