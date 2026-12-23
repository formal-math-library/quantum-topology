import Canon.InfinityCat.LeftBaseChange
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.InfinityCat.Operators.BaseChangeClass

/-!
# Base change for left adjoints from universal arrows

A transformation `β` between composites through two right adjoints is the exchange map of a
square through the left adjoints.  The component of that square at `x` is the transpose of the
unit at `x` followed by `β`, so base change for the left adjoints holds exactly when `β` carries
universal arrows to the first right adjoint to universal arrows to the second.

See more: Lurie, *Higher Algebra*, 4.7.4.13.

## Main results

* `InfinityCat.Adjunction.exists_isExchangeMap_left`: every transformation is an exchange map.
* `InfinityCat.Adjunction.satisfiesLeftBaseChange_of_isUniversalArrowTo`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.Adjunction

open TwoCells

attribute [local instance] TwoCells.homCategoryQCat

variable {C D C' D' : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {F' : C' ⟶ D'} {G' : D' ⟶ C'}
  {adj : InfinityCat.Adjunction F G} {adj' : InfinityCat.Adjunction F' G'}
  {a : C ⟶ C'} {b : D ⟶ D'}

/-- A transformation with the 2-cell of an exchange map is an exchange map. -/
theorem isExchangeMap_of_twoCell_eq {α : C.obj ⊗ Δ[1] ⟶ D'.obj}
    {d d' : D.obj ⊗ Δ[1] ⟶ C'.obj} (h : IsExchangeMap adj adj' a b α d)
    (d₀ : ι₀ ≫ d' = (G ≫ a).hom) (d₁ : ι₁ ≫ d' = (b ≫ G').hom)
    (e : twoCell (f := G ≫ a) (g := b ≫ G') d h.2.2.1 h.2.2.2.1 = twoCell d' d₀ d₁) :
    IsExchangeMap adj adj' a b α d' := by
  obtain ⟨α₀, α₁, p₀, p₁, σ, τ, σ₂, σ₀, τ₂, τ₀, στ⟩ := h
  have r : ∀ {x : D.obj ⊗ Δ[1] ⟶ C'.obj}, ι₀ ≫ x = (G ≫ a).hom → ι₁ ≫ x = (b ≫ G').hom →
      ι₀ ≫ x ≫ F'.hom = ((G ≫ a) ≫ F').hom ∧ ι₁ ≫ x ≫ F'.hom = ((b ≫ G') ≫ F').hom :=
    fun x₀ x₁ => ⟨by rw [← Category.assoc, x₀]; rfl, by rw [← Category.assoc, x₁]; rfl⟩
  have s₀ : ι₀ ≫ (b.hom ▷ Δ[1]) ≫ adj'.counit = ((b ≫ G') ≫ F').hom := by
    rw [ι₀_comp_assoc, adj'.ι₀_counit]; rfl
  have s₁ : ι₁ ≫ (b.hom ▷ Δ[1]) ≫ adj'.counit = b.hom := by
    rw [ι₁_comp_assoc, adj'.ι₁_counit, Category.comp_id]
  have c₀ : ι₀ ≫ (D.obj ◁ stdSimplex.δ 1) ≫ τ = ((G ≫ a) ≫ F').hom := by
    rw [← Category.assoc, ← ι₀_whiskerLeft_δ_two, Category.assoc, τ₂, (r p₀ p₁).1]
  have c₁ : ι₁ ≫ (D.obj ◁ stdSimplex.δ 1) ≫ τ = b.hom := by
    rw [← Category.assoc, ← ι₁_whiskerLeft_δ_zero, Category.assoc, τ₀, s₁]
  have key := (twoCell_comp_twoCell_iff (f := (G ≫ a) ≫ F') (g := (b ≫ G') ≫ F') (k := b) _ _ _
    (r p₀ p₁).1 (r p₀ p₁).2 s₀ s₁ c₀ c₁).2 ⟨τ, τ₂, τ₀, rfl⟩
  have ew : twoCell (f := (G ≫ a) ≫ F') (g := (b ≫ G') ≫ F') (d ≫ F'.hom) (r p₀ p₁).1
        (r p₀ p₁).2 = twoCell (d' ≫ F'.hom) (r d₀ d₁).1 (r d₀ d₁).2 :=
    (twoCell_whiskerRight d p₀ p₁ F' _ _).symm.trans
      ((congrArg (Bicategory.whiskerRight · F') e).trans (twoCell_whiskerRight d' d₀ d₁ F' _ _))
  obtain ⟨τ', t₂, t₀, t₁⟩ := (twoCell_comp_twoCell_iff _ _ _ _ _ _ _ c₀ c₁).1
    ((congrArg (· ≫ _) ew.symm).trans key)
  exact ⟨α₀, α₁, d₀, d₁, σ, τ', σ₂, σ₀, t₂, t₀, στ.trans t₁.symm⟩

/-- **Every transformation between the composites through the right adjoints is an exchange
map.** -/
theorem exists_isExchangeMap_left (adj : InfinityCat.Adjunction F G)
    (adj' : InfinityCat.Adjunction F' G') {a : C ⟶ C'} {b : D ⟶ D'}
    {β : D.obj ⊗ Δ[1] ⟶ C'.obj} (β₀ : ι₀ ≫ β = (G ≫ a).hom) (β₁ : ι₁ ≫ β = (b ≫ G').hom) :
    ∃ α, IsExchangeMap adj adj' a b α β := by
  obtain ⟨α, α₀, α₁, hα⟩ := exists_twoCell_eq
    ((Bicategory.mateEquiv adj.twoCellAdjunction adj'.twoCellAdjunction).symm
      (twoCell (f := G ≫ a) (g := b ≫ G') β β₀ β₁))
  obtain ⟨d, d₀, d₁, hd, hd'⟩ := exists_isExchangeMap adj adj' a b α α₀ α₁
  rw [hα, Equiv.apply_symm_apply] at hd'
  exact ⟨α, isExchangeMap_of_twoCell_eq hd β₀ β₁ hd'⟩

/-- The component of a square at `x` is the transpose of the unit at `x` followed by the
exchange map. -/
theorem component_eq_homEquiv_symm {α : C.obj ⊗ Δ[1] ⟶ D'.obj} {β : D.obj ⊗ Δ[1] ⟶ C'.obj}
    (h : IsExchangeMap adj adj' a b α β) (α₀ : ι₀ ≫ α = (a ≫ F').hom)
    (α₁ : ι₁ ≫ α = (F ≫ b).hom) (β₀ : ι₀ ≫ β = (G ≫ a).hom)
    (β₁ : ι₁ ≫ β = (b ≫ G').hom) (x : C.obj _⦋0⦌) :
    (adj'.homotopyCategoryAdjunction.homEquiv (HomotopyCategory.mk (a.hom.app _ x))
        (HomotopyCategory.mk (b.hom.app _ (F.hom.app _ x)))).symm
        ((HoCat.functor a).map
            (adj.homotopyCategoryAdjunction.unit.app (HomotopyCategory.mk x)) ≫
          HoCat.component β β₀ β₁ (F.hom.app _ x)) =
      HoCat.component α α₀ α₁ x := by
  obtain ⟨d, d₀, d₁, hd, hc⟩ := exists_isExchangeMap_component adj adj' a b α α₀ α₁
  rw [component_eq_of_twoCell_eq (h₀ := β₀) (h₁ := β₁) (h₀' := d₀) (h₁' := d₁)
    (twoCell_eq_of_isExchangeMap h hd) (F.hom.app _ x)]
  have hn := (homotopyNatTrans α α₀ α₁).naturality
    (adj.homotopyCategoryAdjunction.unit.app (HomotopyCategory.mk x))
  refine (CategoryTheory.Adjunction.homEquiv_counit (adj := adj'.homotopyCategoryAdjunction)
    _ _ _).trans ?_
  refine (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (hc (F.hom.app _ x))).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _)
    ((congrArg (· ≫ _) (functor_comp_map a F' _).symm).trans
      (hn.trans (congrArg (_ ≫ ·) (functor_comp_map F b _))))).trans
      ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) ((Functor.map_comp _ _ _).symm.trans
    ((congrArg ((HoCat.functor b).map ·)
      (adj.homotopyCategoryAdjunction.left_triangle_components (HomotopyCategory.mk x))).trans
        (CategoryTheory.Functor.map_id _ _)))).trans (Category.comp_id _)

/-- **Base change for left adjoints from universal arrows**: if `β`, after `a`, carries the
universal arrows to `G` to universal arrows to `G'`, base change holds for the left adjoints. -/
theorem satisfiesLeftBaseChange_of_isUniversalArrowTo (adj : InfinityCat.Adjunction F G)
    (adj' : InfinityCat.Adjunction F' G') {β : D.obj ⊗ Δ[1] ⟶ C'.obj}
    (β₀ : ι₀ ≫ β = (G ≫ a).hom) (β₁ : ι₁ ≫ β = (b ≫ G').hom)
    (h : ∀ (M : ((truncation 2).obj C.obj).HomotopyCategory) (y : D.obj _⦋0⦌)
      (η : M ⟶ (HoCat.functor G).obj (HomotopyCategory.mk y)),
      (HoCat.functor G).IsUniversalArrowTo η →
        Functor.IsUniversalArrowTo (HoCat.functor G') (N := HomotopyCategory.mk (b.hom.app _ y))
          ((HoCat.functor a).map η ≫ HoCat.component β β₀ β₁ y)) :
    SatisfiesLeftBaseChange adj adj' a b β := by
  refine ⟨exists_isExchangeMap_left adj adj' β₀ β₁, fun α hα => ?_⟩
  have α₀ : ι₀ ≫ α = (a ≫ F').hom := hα.1
  have α₁ : ι₁ ≫ α = (F ≫ b).hom := hα.2.1
  refine (isInvertibleTransformation_iff_isIso α α₀ α₁).2 fun x => ?_
  refine (congrArg (fun m => IsIso m) (component_eq_homEquiv_symm hα α₀ α₁ β₀ β₁ x)).mp ?_
  exact (adj'.homotopyCategoryAdjunction.isUniversalArrowTo_iff _).1
    (h _ _ _ (adj.homotopyCategoryAdjunction.isUniversalArrowTo_unit (HomotopyCategory.mk x)))

end InfinityCat.Adjunction
