import Canon.Lemmas.FurtherTheory.BordismLooping.InducedStructure

/-!
# The induced symmetric monoidal structure is unique

A map of `Γ`-objects induces exactly one symmetric monoidal structure on its functor of homotopy
categories, for given comparisons of the source and the target: such a structure is determined by
its comparisons of the tensor products of the two images of the objects over `⟨2⟩`.

## Main results

* `FurtherTheory.braided_ext`
* `FurtherTheory.existsUnique_isInducedMonoidal`
-/

universe u v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory HigherCat HigherCat.Bridge

namespace FurtherTheory

/-- The comparison of units of a monoidal functor is determined by its comparisons of tensor
products. -/
theorem monoidal_ε_eq_of_μ_eq {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂}
    [Category.{v₂} D] [MonoidalCategory D] {F : C ⥤ D} (b b' : F.Monoidal)
    (h : ∀ X Y, b.μ X Y = b'.μ X Y) : b.ε = b'.ε := by
  have h₁ : b.ε ▷ F.obj (𝟙_ C) = b'.ε ▷ F.obj (𝟙_ C) := by
    have e := (b.left_unitality (𝟙_ C)).symm.trans (b'.left_unitality (𝟙_ C))
    rw [h] at e
    have : IsIso (b'.μ (𝟙_ C) (𝟙_ C)) := (@Functor.Monoidal.μIso _ _ _ _ _ _ F b' _ _).isIso_hom
    rwa [← Category.assoc, ← Category.assoc, cancel_mono, cancel_mono] at e
  have : IsIso b'.ε := (@Functor.Monoidal.εIso _ _ _ _ _ _ F b').isIso_hom
  have h₂ : b.ε ▷ 𝟙_ D ≫ F.obj (𝟙_ C) ◁ b'.ε = b'.ε ▷ 𝟙_ D ≫ F.obj (𝟙_ C) ◁ b'.ε := by
    rw [← whisker_exchange, ← whisker_exchange, h₁]
  rwa [cancel_mono, whiskerRight_iff] at h₂

variable {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
  [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]

/-- A symmetric monoidal structure of a functor from the homotopy category of a symmetric monoidal
Segal space is determined by its comparisons of the tensor products of the two images of the objects
over `⟨2⟩`. -/
theorem braided_ext (hA : IsSymmetricMonoidal A) {D : Type u₂} [Category.{v₂} D]
    [MonoidalCategory D] [BraidedCategory D] {F : hoCat (A.obj (1 : ℕ)) ⥤ D} {b b' : F.Braided}
    (h : ∀ T : hoCat (A.obj (2 : ℕ)),
      b.μ ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj T)
          ((hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj T) = b'.μ _ _) : b = b' := by
  have := isEquivalence_segalPair hA
  have hμ : ∀ X Y, b.μ X Y = b'.μ X Y := fun X Y => by
    let P := (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)))
    let T := P.objPreimage (X, Y)
    let e : P.obj T ≅ (X, Y) := P.objObjPreimageIso (X, Y)
    have key (c : F.Braided) : (F.map e.hom.1 ⊗ₘ F.map e.hom.2) ≫ c.μ X Y =
        c.μ (P.obj T).1 (P.obj T).2 ≫ F.map (e.hom.1 ⊗ₘ e.hom.2) :=
      Functor.LaxMonoidal.μ_natural F e.hom.1 e.hom.2
    have : IsIso e.hom.1 := ((CategoryTheory.Prod.fst _ _).mapIso e).isIso_hom
    have : IsIso e.hom.2 := ((CategoryTheory.Prod.snd _ _).mapIso e).isIso_hom
    exact (cancel_epi (F.map e.hom.1 ⊗ₘ F.map e.hom.2)).1 ((key b).trans
      ((congrArg (· ≫ F.map (e.hom.1 ⊗ₘ e.hom.2)) (h T)).trans (key b').symm))
  exact Functor.Braided.toMonoidal_injective _ (Functor.Monoidal.toLaxMonoidal_injective _
    (Functor.LaxMonoidal.ext (monoidal_ε_eq_of_μ_eq _ _ hμ) (funext₂ hμ)))

variable [MonoidalCategory (hoCat (B.obj (1 : ℕ)))] [SymmetricCategory (hoCat (B.obj (1 : ℕ)))]

/-- **The induced symmetric monoidal structure is unique**: the comparisons of tensor products and
of units are fixed by those of the source and the target. -/
theorem existsUnique_isInducedMonoidal (cA : InducedComparisons A) (cB : InducedComparisons B)
    (f : A ⟶ B) :
    ∃! b : (hoCat.map (f.app (1 : ℕ))).Braided,
      @IsInducedMonoidal _ _ _ _ _ _ cA cB f b.toLaxMonoidal := by
  obtain ⟨b, hb⟩ := exists_isInducedMonoidal cA cB f
  exact ⟨b, hb, fun b' hb' => braided_ext cA.isSymmetricMonoidal fun T =>
    (cancel_mono ((hoCat.map (f.app (1 : ℕ))).map (cA.tensorIso.hom.app T))).1
      ((hb'.1 T).trans (hb.1 T).symm)⟩

end FurtherTheory
