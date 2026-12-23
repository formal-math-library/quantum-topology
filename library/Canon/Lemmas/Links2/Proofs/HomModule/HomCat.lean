/-
The two versions of the module categories of 1-morphisms.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Functor
import Canon.Lemmas.TensorCat.Dual.BalancedData
import Canon.Published2.HomModule.Basic

/-!
# The module categories of 1-morphisms in a larger universe

`CategoryTheory.Bicategory.HomCat a b` is the category of 1-morphisms `a ⟶ b` with its objects in a
larger universe, a module category over the monoidal category `CategoryTheory.Bicategory.EndCat a`
of 1-endomorphisms of `a`. It is the module category `Published2.HomModule.homModule`.

* `Published2.Links.HomModule.endCatEquivalence`: the monoidal categories of 1-endomorphisms.
* `Published2.Links.HomModule.isEquivalence_forgetHom`: the module categories of 1-morphisms.
* `Published2.Links.HomModule.homModulePseudofunctor_eq`: the pseudofunctors of 1-morphisms.
-/

namespace Published2.Links.HomModule

open CategoryTheory Bicategory MonoidalOpposite Published2.HomModule

universe w w' v u

section FiniteSemisimple

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- A finite semisimple category is a finite abelian category and a semisimple one. -/
theorem isFiniteAbelian_and_isSemisimple (h : Linear.IsFiniteSemisimple k C) :
    TensorCat.IsFiniteAbelian k C ∧ TensorCat.IsSemisimple C := by
  have := h.1
  obtain ⟨s, hs⟩ := h.2.2
  have schur {S T : C} (hS : Simple S) (hT : Simple T) (t : S ⟶ T) (ht : t ≠ 0) : IsIso t :=
    h.isIso_of_ne_zero ht
  have dec (X : C) : ∃ (n : ℕ) (S : Fin n → C) (c : Limits.Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty c.IsBilimit ∧ Nonempty (X ≅ c.pt) := by
    obtain ⟨n, S, c, hS, hc, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
    exact ⟨n, S, c, hS, hc, ⟨e.symm⟩⟩
  refine ⟨SemisimpleAbelian.isFiniteAbelian_of_schur k _ schur (fun S T _ _ => h.2.1 S T) dec
    (fun j => (s.equivFin.symm j).1) fun A hA => Or.inr ?_,
    SemisimpleAbelian.isSemisimple_of_schur C _ schur dec⟩
  obtain ⟨S, hS, hA⟩ := hs A hA
  exact ⟨s.equivFin ⟨S, hS⟩, by rwa [Equiv.symm_apply_apply]⟩

end FiniteSemisimple

variable (k : Type w) [Field k] {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] {a b : B}

/-- The two categories of 1-endomorphisms of `a` are equivalent. -/
def endCatEquivalence (a : B) : EndCat a ≌ (endCat k a).carrier where
  functor := { obj := fun X => mop X.hom, map := fun f => Quiver.Hom.mop f }
  inverse := { obj := fun X => EndCat.of (unmop X), map := fun f => Quiver.Hom.unmop f }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.id_comp _

/-- The equivalence of the categories of 1-endomorphisms is monoidal. -/
instance (a : B) : (endCatEquivalence k a).functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun X Y Z => Quiver.Hom.unmop_inj <| by
        change Z.hom ◁ 𝟙 (Y.hom ≫ X.hom) ≫ 𝟙 _ ≫ (α_ Z.hom Y.hom X.hom).inv =
          (α_ Z.hom Y.hom X.hom).inv ≫ 𝟙 (Z.hom ≫ Y.hom) ▷ X.hom ≫ 𝟙 _
        simp
      left_unitality := fun X => Quiver.Hom.unmop_inj <| by
        change (ρ_ X.hom).hom = X.hom ◁ 𝟙 (𝟙 a) ≫ 𝟙 _ ≫ (ρ_ X.hom).hom
        simp
      right_unitality := fun X => Quiver.Hom.unmop_inj <| by
        change (λ_ X.hom).hom = 𝟙 (𝟙 a) ▷ X.hom ≫ 𝟙 _ ≫ (λ_ X.hom).hom
        simp }

variable [MonoidalPreadditive (EndCat a)] [MonoidalLinear k (EndCat a)]

section Object

variable (h : Linear.IsFiniteSemisimple k (a ⟶ b)) [TensorCat.IsFiniteAbelian k (a ⟶ b)]
  [TensorCat.IsSemisimple (a ⟶ b)]

/-- The functor between the two module categories of 1-morphisms. -/
abbrev forgetHom :
    (Bicategory.homModule a b k h).carrier ⥤ (Published2.HomModule.homModule k a b).carrier :=
  HomCat.forget

/-- The functor between the two module categories commutes with the actions of 1-endomorphisms. -/
def forgetHomLinearOver :
    TensorCat.RightLinearOver (endCatEquivalence k a).functor (forgetHom k h) where
  iso _ _ := Iso.refl _
  naturality_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  naturality_right _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  associativity X f g := by
    change 𝟙 _ ≫ 𝟙 (g.hom ≫ f.hom) ▷ X.hom ≫ (α_ g.hom f.hom X.hom).hom =
      (α_ g.hom f.hom X.hom).hom ≫ 𝟙 _ ≫ g.hom ◁ 𝟙 (f.hom ≫ X.hom)
    simp
  unitality X := by
    change 𝟙 _ ≫ 𝟙 (𝟙 a) ▷ X.hom ≫ (λ_ X.hom).hom = (λ_ X.hom).hom
    simp

/-- The two module categories of 1-morphisms are equivalent: the functor between them is a linear
equivalence that commutes with the actions of the 1-endomorphisms. -/
theorem isEquivalence_forgetHom :
    (forgetHom k h).IsEquivalence ∧ (forgetHom k h).Additive ∧ (forgetHom k h).Linear k ∧
      Nonempty (TensorCat.RightLinearOver (endCatEquivalence k a).functor (forgetHom k h)) :=
  ⟨⟨⟨fun h => h⟩, ⟨fun f => ⟨f, rfl⟩⟩, ⟨fun X => ⟨⟨X⟩, ⟨Iso.refl _⟩⟩⟩⟩, ⟨rfl⟩, ⟨fun _ _ => rfl⟩,
    ⟨forgetHomLinearOver k h⟩⟩

end Object

variable (h : ∀ b : B, Linear.IsFiniteSemisimple k (a ⟶ b))
  [∀ b : B, TensorCat.IsFiniteAbelian k (a ⟶ b)] [∀ b : B, TensorCat.IsSemisimple (a ⟶ b)]

open Functor.OplaxRightLinear in
/-- The equivalences between the module categories of 1-morphisms carry one pseudofunctor to the
other: the module functor of a 1-morphism with its structure, the transformation of a 2-morphism,
and the constraints at identities and at composites. -/
theorem homModulePseudofunctor_eq {b c d : B} {f f' : b ⟶ c} (θ : f ⟶ f') (g : c ⟶ d)
    (X : HomCat a b) (x : EndCat a) :
    ((homModulePseudofunctor k h).map f).functor ⋙ forgetHom k (h c) =
        forgetHom k (h b) ⋙ ((homPseudofunctor k a).map f).functor ∧
      (forgetHom k (h c)).map (δᵣ ((homModulePseudofunctor k h).map f).functor X x) =
        δᵣ ((homPseudofunctor k a).map f).functor ((forgetHom k (h b)).obj X)
          ((endCatEquivalence k a).functor.obj x) ∧
      (forgetHom k (h c)).map (((homModulePseudofunctor k h).map₂ θ).1.app X) =
        ((homPseudofunctor k a).map₂ θ).1.app ((forgetHom k (h b)).obj X) ∧
      (forgetHom k (h b)).map (((homModulePseudofunctor k h).mapId b).hom.1.app X) =
        ((homPseudofunctor k a).mapId b).hom.1.app ((forgetHom k (h b)).obj X) ∧
      (forgetHom k (h d)).map (((homModulePseudofunctor k h).mapComp f g).hom.1.app X) =
        ((homPseudofunctor k a).mapComp f g).hom.1.app ((forgetHom k (h b)).obj X) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Published2.Links.HomModule
