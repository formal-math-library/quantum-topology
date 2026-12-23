import Canon.Lemmas.Links2.DeEquivariantization.FreeTensor

/-!
# Translations of free modules

Let `A` be the algebra of functions on a finite group `G` in a tensor category `D` over the
representations of `G`.  Right translation of the coefficients is an isomorphism from the translate
of a free module `A ⊗ X` to the free module.

## Main definition

* `Published2.DeEquivariantization.freeTranslation T g X`: this isomorphism.
-/

open CategoryTheory MonoidalCategory MonObj

universe v₁ u₁ u

namespace Published2.DeEquivariantization

open FreeModule

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  (T : CentralFunctor (Rep.FinDim k G) D)

/-- Right translations by `g` and then by `h` compose to the one by `h * g`. -/
theorem regularTranslation_comp (g h : G) :
    (T.regularTranslation g).hom ≫ (T.regularTranslation h).hom =
      (T.regularTranslation (h * g)).hom :=
  congrArg Mon.Hom.hom (((T.toFunctor ⋙ Center.forget D).mapMon.map_comp _ _).symm.trans
    (congrArg (T.toFunctor ⋙ Center.forget D).mapMon.map
      (Rep.FinDim.regularAlgebraTranslation_comp k G g h)))

/-- Right translation by the unit element is the identity. -/
theorem regularTranslation_one : (T.regularTranslation 1).hom = 𝟙 T.regularAlgebra.X :=
  congrArg Mon.Hom.hom ((congrArg (T.toFunctor ⋙ Center.forget D).mapMon.map
    (Rep.FinDim.regularAlgebraTranslation_one k G)).trans
      ((T.toFunctor ⋙ Center.forget D).mapMon.map_id _))

/-- An automorphism `σ` of the algebra `A` with inverse `τ` extends to the free module `A ⊗ X`, with
values in the free module on which `A` acts through `τ`. -/
theorem smul_whiskerRight {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {A : C} [MonObj A]
    (σ τ : A ⟶ A) [IsMonHom σ] (h : τ ≫ σ = 𝟙 A) (X : C) :
    (τ ▷ (A ⊗ X) ≫ (α_ A A X).inv ≫ μ[A] ▷ X) ≫ σ ▷ X =
      A ◁ (σ ▷ X) ≫ (α_ A A X).inv ≫ μ[A] ▷ X := by
  simp only [Category.assoc]
  rw [associator_inv_naturality_left_assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight, IsMonHom.mul_hom σ,
    MonoidalCategory.tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, h, id_whiskerRight,
    Category.id_comp]

/-- Right translation by `g` of the coefficients of a free module. -/
noncomputable def freeTranslationHom (g : G) (X : D) :
    (T.translationFunctor g).obj ((freeLeft T.regularAlgebra.X).obj X) ⟶
      (freeLeft T.regularAlgebra.X).obj X :=
  Mod.Hom.mk' ((T.regularTranslation g).hom ▷ X) (smul_whiskerRight _ (T.regularTranslation g⁻¹).hom
    (by rw [regularTranslation_comp, mul_inv_cancel, regularTranslation_one]) X)

/-- Right translation by `g` of the coefficients is an isomorphism from the translate by `g` of a
free module to the free module. -/
noncomputable def freeTranslation (g : G) (X : D) :
    (T.translationFunctor g).obj ((freeLeft T.regularAlgebra.X).obj X) ≅
      (freeLeft T.regularAlgebra.X).obj X :=
  haveI : IsIso (freeTranslationHom T g X).hom :=
    ⟨(T.regularTranslation g⁻¹).hom ▷ X,
      (comp_whiskerRight _ _ _).symm.trans (by
        rw [regularTranslation_comp, inv_mul_cancel, regularTranslation_one]
        exact id_whiskerRight _ _),
      (comp_whiskerRight _ _ _).symm.trans (by
        rw [regularTranslation_comp, mul_inv_cancel, regularTranslation_one]
        exact id_whiskerRight _ _)⟩
  haveI := isIso_of_isIso_hom (freeTranslationHom T g X)
  asIso (freeTranslationHom T g X)

/-- The translations fix the generating object. -/
theorem freeUnit_translation (g : G) (X : D) :
    freeUnit T.regularAlgebra.X X ≫ (T.regularTranslation g).hom ▷ X =
      freeUnit T.regularAlgebra.X X := by
  unfold freeUnit
  rw [Category.assoc, ← comp_whiskerRight, IsMonHom.one_hom]

/-- Morphisms of modules out of a translated free module are equal when they agree on the generating
object. -/
theorem translation_hom_ext (g : G) (X : D) {M : Mod D T.regularAlgebra.X}
    (φ ψ : (T.translationFunctor g).obj ((freeLeft T.regularAlgebra.X).obj X) ⟶ M)
    (h : freeUnit T.regularAlgebra.X X ≫ φ.hom = freeUnit T.regularAlgebra.X X ≫ ψ.hom) :
    φ = ψ := by
  have e : freeUnit T.regularAlgebra.X X ≫ (freeTranslation T g X).inv.hom =
      freeUnit T.regularAlgebra.X X :=
    (congrArg (· ≫ (freeTranslation T g X).inv.hom) (freeUnit_translation T g X)).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (freeUnit T.regularAlgebra.X X ≫ ·)
        (congrArg Mod.Hom.hom (freeTranslation T g X).hom_inv_id)).trans (Category.comp_id _)))
  rw [← cancel_epi (freeTranslation T g X).inv]
  refine ((adjunction T.regularAlgebra.X).homEquiv X M).injective ?_
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ.hom) e)).trans
    (h.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ψ.hom) e)).symm)

end Published2.DeEquivariantization
