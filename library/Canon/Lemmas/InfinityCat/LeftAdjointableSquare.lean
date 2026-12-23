import Canon.InfinityCat.AdjointableSquare
import Canon.Lemmas.CategoryTheory.Bicategory.MateUnique
import Canon.Lemmas.InfinityCat.LeftExchange

/-!
# Left adjointable squares and base change

A square of functors of quasicategories with two parallel right adjoints is left adjointable
exactly when base change holds for one pair of left adjoints: an exchange map of a transformation
is its mate in the homotopy 2-category.

## Main results

* `InfinityCat.Adjunction.isLeftAdjointable_iff`: the criterion for any invertible transformation.
* `InfinityCat.Adjunction.isLeftAdjointable_eqToIso_iff`: the criterion for a square that commutes.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.Adjunction

open TwoCells

attribute [local instance] TwoCells.homCategoryQCat

variable {C D C' D' : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {F' : C' ⟶ D'} {G' : D' ⟶ C'}
  {a : C ⟶ C'} {b : D ⟶ D'}

/-- A square filled by the class of a transformation `β` is left adjointable exactly when `β`
satisfies base change for one pair of left adjoints. -/
theorem isLeftAdjointable_iff (adj : InfinityCat.Adjunction F G)
    (adj' : InfinityCat.Adjunction F' G') {α : G ≫ a ≅ b ≫ G'} {β : D.obj ⊗ Δ[1] ⟶ C'.obj}
    (β₀ : ι₀ ≫ β = (G ≫ a).hom) (β₁ : ι₁ ≫ β = (b ≫ G').hom) (e : twoCell β β₀ β₁ = α.hom) :
    IsLeftAdjointable α ↔ SatisfiesLeftBaseChange adj adj' a b β := by
  have key : ∀ {δ : C.obj ⊗ Δ[1] ⟶ D'.obj} (h : IsExchangeMap adj adj' a b δ β),
      twoCell (f := a ≫ F') (g := F ≫ b) δ h.1 h.2.1 =
        (Bicategory.mateEquiv adj.twoCellAdjunction adj'.twoCellAdjunction).symm α.hom := by
    intro δ h
    obtain ⟨d, d₀, d₁, hd, hd'⟩ := exists_isExchangeMap adj adj' a b δ h.1 h.2.1
    exact (Equiv.eq_symm_apply _).2 (hd'.symm.trans ((twoCell_eq_of_isExchangeMap hd h).trans e))
  constructor
  · rintro ⟨F₀, F₀', adj₀, adj₀', h₀⟩
    refine ⟨exists_isExchangeMap_left adj adj' β₀ β₁, fun δ hδ => ?_⟩
    have hi := Bicategory.isIso_mate_of_isIso adj₀ adj.twoCellAdjunction adj₀'
      adj'.twoCellAdjunction α.hom
    rw [← key hδ] at hi
    exact @isInvertibleTransformation_of_isIso_twoCell _ _ _ _ δ hδ.1 hδ.2.1 hi
  · rintro ⟨⟨δ, hδ⟩, h⟩
    refine ⟨F, F', adj.twoCellAdjunction, adj'.twoCellAdjunction, ?_⟩
    rw [← key hδ]
    exact isIso_twoCell (f := a ≫ F') (g := F ≫ b) δ hδ.1 hδ.2.1 (h δ hδ)

/-- A square that commutes is left adjointable exactly when its constant transformation satisfies
base change for one pair of left adjoints. -/
theorem isLeftAdjointable_eqToIso_iff (adj : InfinityCat.Adjunction F G)
    (adj' : InfinityCat.Adjunction F' G') (w : G ≫ a = b ≫ G') :
    IsLeftAdjointable (eqToIso w) ↔
      SatisfiesLeftBaseChange adj adj' a b (fst D.obj Δ[1] ≫ (G ≫ a).hom) := by
  have e : ∀ {k : D ⟶ C'} (w : G ≫ a = k) (h₁ : ι₁ ≫ fst D.obj Δ[1] ≫ (G ≫ a).hom = k.hom),
      twoCell (g := k) (fst D.obj Δ[1] ≫ (G ≫ a).hom) (ι₀_fst_assoc _ _) h₁ = eqToHom w := by
    rintro _ rfl h₁
    exact twoCell_fst _ _ _
  exact isLeftAdjointable_iff adj adj' _
    ((ι₁_fst_assoc _ _).trans (congrArg (fun v : D ⟶ C' => v.hom) w)) (e w _)

end InfinityCat.Adjunction
