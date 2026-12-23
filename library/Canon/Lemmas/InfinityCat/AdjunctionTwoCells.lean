import Canon.InfinityCat.Adjunction
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Adjunctions of infinity-categories in the homotopy 2-category

Riehl and Verity define adjunctions and adjoint equivalences of infinity-categories in their
homotopy 2-category.  The adjunctions of the library give representatives of the unit and of the
counit; adjoint equivalences are the adjunctions whose unit and counit are isomorphisms there.

## Main results

* `InfinityCat.exists_bicategoryAdjunction_isAdjointEquivalence_iff`
-/

universe u

open CategoryTheory SSet

namespace InfinityCat

open TwoCells

attribute [local instance] TwoCells.homCategoryQCat

/-- **Adjunctions and adjoint equivalences are those of the homotopy 2-category of
quasicategories**: an adjunction gives one there, with the classes of its unit and of its counit,
every adjunction there arises in this way, and the adjoint equivalences are those with an invertible
unit and an invertible counit. -/
theorem exists_bicategoryAdjunction_isAdjointEquivalence_iff {C D : SSet.QCat.{u}} (F : C ⟶ D)
    (G : D ⟶ C) : ∃ Φ : Adjunction F G → Bicategory.Adjunction F G, Function.Surjective Φ ∧
      ∀ adj : Adjunction F G, (Φ adj).unit = twoCell adj.unit adj.ι₀_unit adj.ι₁_unit ∧
        (Φ adj).counit = twoCell adj.counit adj.ι₀_counit adj.ι₁_counit ∧
        (adj.IsAdjointEquivalence ↔ IsIso (Φ adj).unit ∧ IsIso (Φ adj).counit) := by
  refine ⟨fun adj =>
    { unit := twoCell adj.unit adj.ι₀_unit adj.ι₁_unit
      counit := twoCell adj.counit adj.ι₀_counit adj.ι₁_counit
      left_triangle := (leftZigzag_twoCell_iff _ _ _ _ _ _).2 adj.left_triangle
      right_triangle := (rightZigzag_twoCell_iff _ _ _ _ _ _).2 adj.right_triangle },
    fun b => ?_, fun adj => ⟨rfl, rfl, fun h => ⟨isIso_twoCell _ _ _ h.1, isIso_twoCell _ _ _ h.2⟩,
      fun h => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨unit, u₀, u₁, hu⟩ := exists_twoCell_eq b.unit
    obtain ⟨counit, c₀, c₁, hc⟩ := exists_twoCell_eq b.counit
    exact ⟨⟨unit, counit, u₀, u₁, c₀, c₁,
      (leftZigzag_twoCell_iff unit counit u₀ u₁ c₀ c₁).1 (by rw [hu, hc]; exact b.left_triangle),
      (rightZigzag_twoCell_iff unit counit u₀ u₁ c₀ c₁).1 (by rw [hu, hc]; exact b.right_triangle)⟩,
      Bicategory.Adjunction.ext hu hc⟩
  · have : IsIso (twoCell adj.unit adj.ι₀_unit adj.ι₁_unit) := h.1
    exact isInvertibleTransformation_of_isIso_twoCell _ adj.ι₀_unit adj.ι₁_unit
  · have : IsIso (twoCell adj.counit adj.ι₀_counit adj.ι₁_counit) := h.2
    exact isInvertibleTransformation_of_isIso_twoCell _ adj.ι₀_counit adj.ι₁_counit

end InfinityCat
