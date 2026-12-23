import Canon.Lemmas.InfinityCat.Exchange

/-!
# Exchanging adjoints twice

A square of left adjoints that is filled by a natural transformation has an exchange map, and that
exchange map, read as a filler of the square turned by a right angle, has an exchange map in turn.
The latter joins the composites of right adjoints, and in the homotopy 2-category it is the
conjugate of the transformation one started with.  So it is invertible when that one is.

## Main results

* `InfinityCat.Adjunction.twoCell_iteratedExchange`: the result is the conjugate transformation.
* `InfinityCat.Adjunction.isInvertibleTransformation_iteratedExchange`: the invertible square.
* `InfinityCat.Adjunction.twoCell_iteratedExchange_fst`: the constant transformation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

open TwoCells

attribute [local instance] TwoCells.homCategoryQCat

variable {A B C D : SSet.QCat.{u}} {l₁ : A ⟶ B} {r₁ : B ⟶ A} {f₁ : A ⟶ C} {u₁ : C ⟶ A}
  {f₂ : B ⟶ D} {u₂ : D ⟶ B} {l₂ : C ⟶ D} {r₂ : D ⟶ C}

/-- **Exchanging adjoints twice** gives the conjugate of the transformation one started with. -/
theorem Adjunction.twoCell_iteratedExchange
    {adj₁ : InfinityCat.Adjunction l₁ r₁} {adj₂ : InfinityCat.Adjunction l₂ r₂}
    {adj₃ : InfinityCat.Adjunction f₁ u₁} {adj₄ : InfinityCat.Adjunction f₂ u₂}
    {t : A.obj ⊗ Δ[1] ⟶ D.obj} {γ : B.obj ⊗ Δ[1] ⟶ C.obj} {β : D.obj ⊗ Δ[1] ⟶ A.obj}
    (hγ : IsExchangeMap adj₁ adj₂ f₁ f₂ t γ) (hβ : IsExchangeMap adj₄ adj₃ r₁ r₂ γ β) :
    twoCell (C := D) (D := A) (f := u₂ ≫ r₁) (g := r₂ ≫ u₁) β hβ.2.2.1 hβ.2.2.2.1 =
      Bicategory.conjugateEquiv (adj₁.twoCellAdjunction.comp adj₄.twoCellAdjunction)
        (adj₃.twoCellAdjunction.comp adj₂.twoCellAdjunction) (twoCell t hγ.1 hγ.2.1) := by
  obtain ⟨γ', γ₀', γ₁', hγ', eγ⟩ := adj₁.exists_isExchangeMap adj₂ f₁ f₂ t hγ.1 hγ.2.1
  obtain ⟨β', β₀', β₁', hβ', eβ⟩ :=
    adj₄.exists_isExchangeMap adj₃ r₁ r₂ γ hγ.2.2.1 hγ.2.2.2.1
  have e₁ : twoCell (C := B) (D := C) (f := r₁ ≫ f₁) (g := f₂ ≫ r₂) γ hγ.2.2.1 hγ.2.2.2.1 =
      Bicategory.mateEquiv adj₁.twoCellAdjunction adj₂.twoCellAdjunction
        (twoCell t hγ.1 hγ.2.1) :=
    (Adjunction.twoCell_eq_of_isExchangeMap hγ hγ').trans eγ
  refine ((Adjunction.twoCell_eq_of_isExchangeMap hβ hβ').trans eβ).trans ?_
  rw [e₁]
  exact Bicategory.iterated_mateEquiv_conjugateEquiv _ _ _ _ _

/-- **Exchanging adjoints twice in an invertible square gives an invertible transformation** between
the composites of right adjoints. -/
theorem Adjunction.isInvertibleTransformation_iteratedExchange
    {adj₁ : InfinityCat.Adjunction l₁ r₁} {adj₂ : InfinityCat.Adjunction l₂ r₂}
    {adj₃ : InfinityCat.Adjunction f₁ u₁} {adj₄ : InfinityCat.Adjunction f₂ u₂}
    {t : A.obj ⊗ Δ[1] ⟶ D.obj} {γ : B.obj ⊗ Δ[1] ⟶ C.obj} {β : D.obj ⊗ Δ[1] ⟶ A.obj}
    (hγ : IsExchangeMap adj₁ adj₂ f₁ f₂ t γ) (hβ : IsExchangeMap adj₄ adj₃ r₁ r₂ γ β)
    (ht : IsInvertibleTransformation t) : IsInvertibleTransformation β := by
  have hT : IsIso (twoCell (C := A) (D := D) (f := f₁ ≫ l₂) (g := l₁ ≫ f₂) t hγ.1 hγ.2.1) :=
    isIso_twoCell (C := A) (D := D) (f := f₁ ≫ l₂) (g := l₁ ≫ f₂) t hγ.1 hγ.2.1 ht
  have : IsIso (twoCell (C := D) (D := A) (f := u₂ ≫ r₁) (g := r₂ ≫ u₁) β hβ.2.2.1
      hβ.2.2.2.1) := by
    rw [Adjunction.twoCell_iteratedExchange hγ hβ]
    apply +allowSynthFailures Bicategory.conjugateEquiv_iso
    exact hT
  exact isInvertibleTransformation_of_isIso_twoCell (C := D) (D := A) (f := u₂ ≫ r₁)
    (g := r₂ ≫ u₁) β hβ.2.2.1 hβ.2.2.2.1

/-- When both composites of left adjoints are the same, the constant transformation gives the
identity. -/
theorem Adjunction.twoCell_iteratedExchange_fst {adj₁ : InfinityCat.Adjunction l₁ r₁}
    {adj₂ : InfinityCat.Adjunction f₂ u₂} {γ : B.obj ⊗ Δ[1] ⟶ B.obj} {β : D.obj ⊗ Δ[1] ⟶ A.obj}
    (hγ : IsExchangeMap adj₁ adj₂ l₁ f₂ (fst _ _ ≫ (l₁ ≫ f₂).hom) γ)
    (hβ : IsExchangeMap adj₂ adj₁ r₁ u₂ γ β) :
    twoCell (C := D) (D := A) (f := u₂ ≫ r₁) (g := u₂ ≫ r₁) β hβ.2.2.1 hβ.2.2.2.1 =
      𝟙 (u₂ ≫ r₁) := by
  rw [Adjunction.twoCell_iteratedExchange hγ hβ]
  exact (congrArg _ (twoCell_fst (l₁ ≫ f₂) _ _)).trans (Bicategory.conjugateEquiv_id _)

end InfinityCat
