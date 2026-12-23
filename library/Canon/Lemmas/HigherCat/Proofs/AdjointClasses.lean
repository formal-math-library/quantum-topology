import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.CobordismLurie.HomotopyBicategory.Proofs.AdjunctionTransfer
import Canon.Lemmas.CategoryTheory.AdjointDuals
import Canon.Lemmas.CobordismLow.DimensionTwo.LocalSection
import Canon.Lemmas.HigherCat.GammaDiagramMonoidal
import Canon.Lemmas.Links2.GammaTensor

/-!
# Adjoints among isomorphism classes of 1-morphisms

In a bicategory the isomorphism class of a 1-morphism has at most one right adjoint class, and these
classes compose. In a symmetric monoidal bicategory they are moreover stable under products.

## Main definitions

* `StatementNotions.HomotopyOneCategory.AreAdjoint φ ψ`: the classes `φ` and `ψ` are the left and the
  right adjoint of an adjunction.
* `StatementNotions.HomotopyOneCategory.adjointRelation`: the formal properties of these classes.

## Main results

* `StatementNotions.HomotopyOneCategory.areAdjoint_homMk_iff`
* `StatementNotions.HomotopyOneCategory.areAdjoint_tensorFunctor_map`: products of adjoint classes.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace StatementNotions.HomotopyOneCategory

variable {B : Type*} [Bicategory B]

/-- The classes `φ` and `ψ` of 1-morphisms are adjoint: representatives of them are the left and the
right adjoint of an adjunction. -/
def AreAdjoint ⦃a b : HomotopyOneCategory B⦄ (φ : a ⟶ b) (ψ : b ⟶ a) : Prop :=
  ∃ (f : a.as ⟶ b.as) (g : b.as ⟶ a.as), homMk f = φ ∧ homMk g = ψ ∧ Nonempty (f ⊣ g)

/-- All representatives of adjoint classes are adjoint. -/
theorem areAdjoint_homMk_iff {a b : B} {f : a ⟶ b} {g : b ⟶ a} :
    AreAdjoint (homMk f) (homMk g) ↔ Nonempty (f ⊣ g) := by
  refine ⟨fun ⟨f', g', hf, hg, h⟩ => ?_, fun h => ⟨f, g, rfl, rfl, h⟩⟩
  obtain ⟨i⟩ := homMk_eq_iff.1 hf
  obtain ⟨j⟩ := homMk_eq_iff.1 hg
  exact CobordismLurie.HomotopyBicategory.nonempty_adjunction_congr i j h

/-- An isomorphism and its inverse are adjoint. -/
theorem areAdjoint_iso {a b : HomotopyOneCategory B} (i : a ≅ b) : AreAdjoint i.hom i.inv := by
  obtain ⟨f, hf⟩ := Quotient.exists_rep i.hom
  obtain ⟨g, hg⟩ := Quotient.exists_rep i.inv
  obtain ⟨η⟩ := homMk_eq_iff.1 ((congrArg₂ (· ≫ ·) hf hg).trans i.hom_inv_id)
  obtain ⟨ε⟩ := homMk_eq_iff.1 ((congrArg₂ (· ≫ ·) hg hf).trans i.inv_hom_id)
  let e := Equivalence.mkOfAdjointifyCounit η.symm ε
  exact ⟨f, g, hf, hg, ⟨⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩⟩⟩

/-- When all 1-morphisms have right adjoints, so do their classes. -/
theorem exists_areAdjoint (h : ∀ (a b : B) (f : a ⟶ b), ∃ g : b ⟶ a, Nonempty (f ⊣ g))
    ⦃a b : HomotopyOneCategory B⦄ (φ : a ⟶ b) : ∃ ψ, AreAdjoint φ ψ := by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep φ
  obtain ⟨g, hg⟩ := h a.as b.as f
  exact ⟨homMk g, f, g, rfl, rfl, hg⟩

namespace AreAdjoint

variable {a b c : HomotopyOneCategory B} {φ : a ⟶ b} {ψ : b ⟶ a}

theorem congr {φ' : a ⟶ b} {ψ' : b ⟶ a} (h : AreAdjoint φ ψ) (e : φ' = φ) (e' : ψ' = ψ) :
    AreAdjoint φ' ψ' :=
  e ▸ e' ▸ h

/-- Adjoint classes compose. -/
theorem comp {φ' : b ⟶ c} {ψ' : c ⟶ b} (h : AreAdjoint φ ψ) (h' : AreAdjoint φ' ψ') :
    AreAdjoint (φ ≫ φ') (ψ' ≫ ψ) := by
  obtain ⟨f, g, rfl, rfl, ⟨adj⟩⟩ := h
  obtain ⟨f', g', rfl, rfl, ⟨adj'⟩⟩ := h'
  exact ⟨f ≫ f', g' ≫ g, rfl, rfl, ⟨adj.comp adj'⟩⟩

/-- Adjoint classes may be moved along isomorphisms of their ends. -/
theorem conj {a' b' : HomotopyOneCategory B} (h : AreAdjoint φ ψ) (i : a' ≅ a) (j : b' ≅ b) :
    AreAdjoint (i.hom ≫ φ ≫ j.inv) (j.hom ≫ ψ ≫ i.inv) := by
  rw [← Category.assoc j.hom]
  exact (areAdjoint_iso i).comp (h.comp (areAdjoint_iso j.symm))

/-- Classes that are isomorphic to a left adjoint are left adjoints. -/
theorem exists_of_arrowIso {a' b' : HomotopyOneCategory B} {φ' : a' ⟶ b'} (h : AreAdjoint φ ψ)
    (i : Arrow.mk φ' ≅ Arrow.mk φ) : ∃ ψ', AreAdjoint φ' ψ' := by
  refine ⟨_, (h.conj (Arrow.leftFunc.mapIso i) (Arrow.rightFunc.mapIso i)).congr ?_ rfl⟩
  rw [← Category.assoc]
  exact (Iso.eq_comp_inv (Arrow.rightFunc.mapIso i)).2 (Arrow.w i.hom).symm

/-- A class has at most one right adjoint. -/
theorem unique {ψ' : b ⟶ a} (h : AreAdjoint φ ψ) (h' : AreAdjoint φ ψ') : ψ = ψ' := by
  obtain ⟨f, g, rfl, rfl, ⟨adj⟩⟩ := h
  obtain ⟨f', g', hf, rfl, ⟨adj'⟩⟩ := h'
  obtain ⟨i⟩ := homMk_eq_iff.1 hf
  exact homMk_eq_iff.2 ⟨conjugateIsoEquiv adj adj' i⟩

/-- A pseudofunctor preserves adjoint classes. -/
theorem map {B' : Type*} [Bicategory B'] (F : B ⥤ᵖ B') (h : AreAdjoint φ ψ) :
    AreAdjoint ((HomotopyOneCategory.map F).map φ) ((HomotopyOneCategory.map F).map ψ) := by
  obtain ⟨f, g, rfl, rfl, ⟨adj⟩⟩ := h
  exact ⟨F.map f, F.map g, rfl, rfl, ⟨F.mapAdjunction adj⟩⟩

/-- Classes are adjoint when their images under two pseudofunctors are, which together are fully
faithful on 1-morphisms. -/
theorem of_map {B₁ B₂ : Type*} [Bicategory B₁] [Bicategory B₂] (F : B ⥤ᵖ B₁) (G : B ⥤ᵖ B₂)
    [∀ x y, ((F.pairing G).mapFunctor x y).Full] [∀ x y, ((F.pairing G).mapFunctor x y).Faithful]
    (h : AreAdjoint ((HomotopyOneCategory.map F).map φ) ((HomotopyOneCategory.map F).map ψ))
    (h' : AreAdjoint ((HomotopyOneCategory.map G).map φ) ((HomotopyOneCategory.map G).map ψ)) :
    AreAdjoint φ ψ := by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep φ
  obtain ⟨g, rfl⟩ := Quotient.exists_rep ψ
  obtain ⟨adj⟩ := areAdjoint_homMk_iff.1 h
  obtain ⟨adj'⟩ := areAdjoint_homMk_iff.1 h'
  exact ⟨f, g, rfl, rfl,
    CobordismLurie.HomotopyBicategory.nonempty_adjunction_of_map (F.pairing G) ⟨adj.prod adj'⟩⟩

end AreAdjoint

section Gamma

open HigherCat

variable {D : SegalGamma ⥤ Bicat.{w, v, u}} (hP : SegalDiagram (D ⋙ functor))
  (hD : ∀ x y : D.obj (2 : ℕ), (Functor.pi' fun i : Fin 2 =>
    (D.map (SegalGamma.segalMorphism 2 i)).mapFunctor x y).IsEquivalence)

include hD in
/-- Products of adjoint classes are adjoint. -/
theorem areAdjoint_tensorFunctor_map {x x' y y' : gammaLevel (D ⋙ functor) 1} {φ : x ⟶ x'}
    {ψ : x' ⟶ x} {φ' : y ⟶ y'} {ψ' : y' ⟶ y} (h : AreAdjoint φ ψ) (h' : AreAdjoint φ' ψ') :
    AreAdjoint (hP.tensorFunctor.map (φ ×ₘ φ')) (hP.tensorFunctor.map (ψ ×ₘ ψ')) := by
  have := hP.isEquivalence_pair
  have hE (a b : D.obj (2 : ℕ)) : ((Pseudofunctor.pairing (D.map (SegalGamma.segalMorphism 2 0))
      (D.map (SegalGamma.segalMorphism 2 1))).mapFunctor a b).IsEquivalence :=
    Published2.GammaTensor.isEquivalence_prod' _ (hD a b)
  let E := (SegalDiagram.pair (D ⋙ functor)).asEquivalence
  refine AreAdjoint.map (D.map gammaFold) (φ := E.inverse.map (φ ×ₘ φ'))
    (ψ := E.inverse.map (ψ ×ₘ ψ')) ?_
  have e := E.fun_inv_map _ _ (φ ×ₘ φ')
  have e' := E.fun_inv_map _ _ (ψ ×ₘ ψ')
  let i := E.counitIso.app (x, y)
  let j := E.counitIso.app (x', y')
  have h₁ := h.conj ((CategoryTheory.Prod.fst _ _).mapIso i)
    ((CategoryTheory.Prod.fst _ _).mapIso j)
  have h₂ := h'.conj ((CategoryTheory.Prod.snd _ _).mapIso i)
    ((CategoryTheory.Prod.snd _ _).mapIso j)
  exact AreAdjoint.of_map (D.map (SegalGamma.segalMorphism 2 0))
    (D.map (SegalGamma.segalMorphism 2 1))
    (h₁.congr (congrArg Prod.fst e) (congrArg Prod.fst e'))
    (h₂.congr (congrArg Prod.snd e) (congrArg Prod.snd e'))

/-- **Adjoints of 1-morphisms of a symmetric monoidal bicategory**, in the form of a diagram over
Segal's category, have the formal properties of adjoints. -/
def adjointRelation :
    letI := hP.monoidalCategory
    CobordismGeneral.Values.AdjointRelation (MonoidalSingleObj (gammaLevel (D ⋙ functor) 1)) :=
  letI := hP.monoidalCategory
  { rel := fun {_ _} (f g : gammaLevel (D ⋙ functor) 1) (φ : f ⟶ g) ψ => AreAdjoint φ ψ
    unique := AreAdjoint.unique
    iso := areAdjoint_iso
    comp := AreAdjoint.comp
    whiskerLeft := fun z _ _ _ _ h =>
      areAdjoint_tensorFunctor_map hP hD (areAdjoint_iso (Iso.refl z)) h
    whiskerRight := fun z _ _ h =>
      areAdjoint_tensorFunctor_map hP hD h (areAdjoint_iso (Iso.refl z)) }

end Gamma

end StatementNotions.HomotopyOneCategory
