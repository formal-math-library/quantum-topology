import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.HoTwoCells
import Canon.Lemmas.IntegralTransform.BaseChange.Product

/-!
# 2-cells into equivalent quasicategories and into products

Composing with an equivalence is an equivalence on categories of functors and 2-cells, and a pair
of 2-cells into two quasicategories is a 2-cell into their product.

## Main results

* `InfinityCat.TwoCells.exists_whiskerRight_eq`: composing with an equivalence is full.
* `InfinityCat.TwoCells.exists_twoCell_pair`: pairs of 2-cells.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.TwoCells

attribute [local instance] TwoCells.homCategoryQCat

variable {X C D : SSet.QCat.{u}}

/-- A 2-cell between composites with an equivalence is one composed with the equivalence. -/
theorem exists_whiskerRight_eq {Φ : C ⟶ D} (h : IsEquivalence Φ.hom) {f g : X ⟶ C}
    (c : f ≫ Φ ⟶ g ≫ Φ) : ∃ γ : f ⟶ g, Bicategory.whiskerRight γ Φ = c := by
  obtain ⟨Ψ, -, -, ⟨η⟩, ⟨ε⟩⟩ := exists_adjoints_of_isEquivalence h
  let e : (X ⟶ C) ≌ (X ⟶ D) := CategoryTheory.Equivalence.mk
    ((Bicategory.postcomposing X C D).obj Φ) ((Bicategory.postcomposing X D C).obj Ψ)
    ((Bicategory.rightUnitorNatIso X C).symm ≪≫ (Bicategory.postcomposing X C C).mapIso η ≪≫
      (Bicategory.associatorNatIsoLeft X Φ Ψ).symm)
    (Bicategory.associatorNatIsoLeft X Ψ Φ ≪≫ (Bicategory.postcomposing X D D).mapIso ε ≪≫
      Bicategory.rightUnitorNatIso X D)
  exact ⟨e.functor.preimage c, e.functor.map_preimage c⟩

/-- Two 2-cells between the composites with the projections of a product come from one 2-cell. -/
theorem exists_twoCell_pair {f g : X ⟶ timesQCat C D}
    (m₁ : f ≫ (ObjectProperty.homMk (fst C.obj D.obj) : timesQCat C D ⟶ C) ⟶
      g ≫ (ObjectProperty.homMk (fst C.obj D.obj) : timesQCat C D ⟶ C))
    (m₂ : f ≫ (ObjectProperty.homMk (snd C.obj D.obj) : timesQCat C D ⟶ D) ⟶
      g ≫ (ObjectProperty.homMk (snd C.obj D.obj) : timesQCat C D ⟶ D)) :
    ∃ m : f ⟶ g,
      Bicategory.whiskerRight m
          (ObjectProperty.homMk (fst C.obj D.obj) : timesQCat C D ⟶ C) = m₁ ∧
        Bicategory.whiskerRight m
          (ObjectProperty.homMk (snd C.obj D.obj) : timesQCat C D ⟶ D) = m₂ := by
  obtain ⟨a, a₀, a₁, rfl⟩ := exists_twoCell_eq m₁
  obtain ⟨b, b₀, b₁, rfl⟩ := exists_twoCell_eq m₂
  have h₀ : ι₀ ≫ lift a b = f.hom := by
    rw [comp_lift, a₀, b₀]
    exact lift_comp_fst_snd f.hom
  have h₁ : ι₁ ≫ lift a b = g.hom := by
    rw [comp_lift, a₁, b₁]
    exact lift_comp_fst_snd g.hom
  have ha : lift a b ≫ fst C.obj D.obj = a := lift_fst _ _
  have hb : lift a b ≫ snd C.obj D.obj = b := lift_snd _ _
  have key : ∀ {K : SSet.QCat.{u}} {s t : X ⟶ K} {k k' : X.obj ⊗ Δ[1] ⟶ K.obj} (_ : k = k')
      (k₀ : ι₀ ≫ k = s.hom) (k₁ : ι₁ ≫ k = t.hom) (k₀' : ι₀ ≫ k' = s.hom)
      (k₁' : ι₁ ≫ k' = t.hom), twoCell k k₀ k₁ = twoCell k' k₀' k₁' := by
    rintro K s t k _ rfl _ _ _ _
    rfl
  let π₁ : timesQCat C D ⟶ C := ObjectProperty.homMk (fst C.obj D.obj)
  let π₂ : timesQCat C D ⟶ D := ObjectProperty.homMk (snd C.obj D.obj)
  have a₀' : ι₀ ≫ lift a b ≫ π₁.hom = (f ≫ π₁).hom := (congrArg (ι₀ ≫ ·) ha).trans a₀
  have a₁' : ι₁ ≫ lift a b ≫ π₁.hom = (g ≫ π₁).hom := (congrArg (ι₁ ≫ ·) ha).trans a₁
  have b₀' : ι₀ ≫ lift a b ≫ π₂.hom = (f ≫ π₂).hom := (congrArg (ι₀ ≫ ·) hb).trans b₀
  have b₁' : ι₁ ≫ lift a b ≫ π₂.hom = (g ≫ π₂).hom := (congrArg (ι₁ ≫ ·) hb).trans b₁
  have e₁ : Bicategory.whiskerRight (twoCell (lift a b) h₀ h₁) π₁ =
      twoCell (lift a b ≫ π₁.hom) a₀' a₁' := twoCell_whiskerRight _ h₀ h₁ π₁ a₀' a₁'
  have e₂ : Bicategory.whiskerRight (twoCell (lift a b) h₀ h₁) π₂ =
      twoCell (lift a b ≫ π₂.hom) b₀' b₁' := twoCell_whiskerRight _ h₀ h₁ π₂ b₀' b₁'
  exact ⟨twoCell (lift a b) h₀ h₁, e₁.trans (key ha _ _ _ _), e₂.trans (key hb _ _ _ _)⟩

end InfinityCat.TwoCells
