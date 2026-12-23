/-
Morphisms of folds with one invertible component.
-/
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Duals.Basic

/-!
# Morphisms of folds with one invertible component

The fold of an object over two labels is the tensor product of its components.  When one of them is
invertible, a morphism between folds comes from one morphism with a given isomorphism as this
component.

## Main statements

* `FurtherProofs.RelativeLoops.existsUnique_map_of_hasInverse`
-/

universe v u

open CategoryTheory CategoryTheory.Prod MonoidalCategory

namespace FurtherProofs.RelativeLoops

open HigherCat HigherCat.SegalDiagram

/-- Tensoring with an isomorphism of invertible objects is bijective on morphisms. -/
private theorem bijective_tensorHom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] {x x' y : C} (φ : x ≅ x') (e : x ⊗ y ≅ 𝟙_ C) (z z' : C) :
    Function.Bijective fun g : z ⟶ z' => φ.hom ⊗ₘ g := by
  have := isEquivalence_tensorLeft_of_tensorIso e (β_ y x ≪≫ e)
  have h : (fun g : z ⟶ z' => φ.hom ⊗ₘ g) =
      (Iso.refl (x ⊗ z)).homCongr (whiskerRightIso φ z') ∘ (tensorLeft x).map := by
    funext g
    simp [tensorHom_def']
  rw [h]
  exact (Equiv.bijective _).comp ⟨(tensorLeft x).map_injective, (tensorLeft x).map_surjective⟩

/-- The same with the isomorphism on the right. -/
private theorem bijective_tensorHom' {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] {x x' y : C} (φ : x ≅ x') (e : x ⊗ y ≅ 𝟙_ C) (z z' : C) :
    Function.Bijective fun g : z ⟶ z' => g ⊗ₘ φ.hom := by
  have h : (fun g : z ⟶ z' => g ⊗ₘ φ.hom) =
      (β_ x z).homCongr (β_ x' z') ∘ fun g : z ⟶ z' => φ.hom ⊗ₘ g := by
    funext g
    simp
  rw [h]
  exact (Equiv.bijective _).comp (bijective_tensorHom φ e z z')

variable {P : SegalGamma ⥤ Cat.{v, u}} (hP : SegalDiagram P)

/-- A morphism of folds comes from one pair of components in a set, if this holds for morphisms of
tensor products. -/
private theorem existsUnique_map_of_existsUnique {A B : gammaLevel P 2}
    {S : Set ((pair P).obj A ⟶ (pair P).obj B)}
    (hS : ∀ t, ∃! p, p ∈ S ∧ hP.tensorFunctor.map p = t)
    (m : (gammaPr P gammaFold).obj A ⟶ (gammaPr P gammaFold).obj B) :
    ∃! F : A ⟶ B, (pair P).map F ∈ S ∧ (gammaPr P gammaFold).map F = m := by
  have := hP.isEquivalence_pair
  have hm (F : A ⟶ B) : (gammaPr P gammaFold).map F = m ↔ hP.tensorFunctor.map ((pair P).map F) =
      hP.pairIso.hom.app A ≫ m ≫ hP.pairIso.inv.app B := by
    rw [← cancel_epi (hP.pairIso.hom.app A), ← hP.pairIso.hom.naturality F, ← Category.assoc]
    exact (hP.pairIso.app B).eq_comp_inv.symm
  simp only [hm]
  obtain ⟨p, hp, h⟩ := hS (hP.pairIso.hom.app A ≫ m ≫ hP.pairIso.inv.app B)
  obtain ⟨F, rfl⟩ := (pair P).map_surjective p
  exact ⟨F, hp, fun F' hF' => (pair P).map_injective (h _ hF')⟩

/-- A morphism of folds comes from one pair of components, one of which is a given isomorphism of
invertible objects. -/
theorem existsUnique_map_of_hasInverse {A B : gammaLevel P 2} (j : Fin 2)
    (φ : (gammaPr P (SegalGamma.segalMorphism 2 j)).obj A ≅
      (gammaPr P (SegalGamma.segalMorphism 2 j)).obj B)
    (h : HasInverse hP ((gammaPr P (SegalGamma.segalMorphism 2 j)).obj A))
    (m : (gammaPr P gammaFold).obj A ⟶ (gammaPr P gammaFold).obj B) :
    ∃! F : A ⟶ B, (gammaPr P (SegalGamma.segalMorphism 2 j)).map F = φ.hom ∧
      (gammaPr P gammaFold).map F = m := by
  let := hP.monoidalCategory
  let := hP.symmetricCategory
  obtain ⟨y, ⟨e⟩⟩ := h
  match j with
  | 0 =>
    refine existsUnique_map_of_existsUnique hP (S := {p | p.1 = φ.hom}) (fun t => ?_) m
    obtain ⟨g, rfl, hg⟩ := (bijective_tensorHom φ e _ _).existsUnique t
    refine ⟨φ.hom ×ₘ g, ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨k, g'⟩ ⟨rfl, h'⟩
    exact Prod.ext rfl (hg _ h')
  | 1 =>
    refine existsUnique_map_of_existsUnique hP (S := {p | p.2 = φ.hom}) (fun t => ?_) m
    obtain ⟨g, rfl, hg⟩ := (bijective_tensorHom' φ e _ _).existsUnique t
    refine ⟨g ×ₘ φ.hom, ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨g', k⟩ ⟨rfl, h'⟩
    exact Prod.ext (hg _ h') rfl

end FurtherProofs.RelativeLoops
