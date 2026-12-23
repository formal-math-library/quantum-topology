/-
Induction to the Drinfeld centre on morphisms.
-/
import Canon.Lemmas.Center.Induction

/-!
# Induction to the Drinfeld centre on morphisms

The morphism `I(V) ⟶ I(W)` of induced objects that corresponds to `f : V ⟶ W`, followed by the unit
of the adjunction, is on every summand `f` between two identities.

* `Published3.adjHom_comp_inductionUnit`: this formula.
-/

noncomputable section

namespace Published3

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C] [RigidCategory C]
  {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
  {V W : C} [HasBiproduct (summand X X' V)] [HasBiproduct (summand X X' W)]
  (h : IsSplitSemisimple k X)

/-- The morphism of induced objects that corresponds to `f` followed by the unit is `f` on each
summand. -/
theorem adjHom_comp_inductionUnit (f : V ⟶ W) :
    adjHom X' V (CenterInduction.halfBraiding X' W h) (f ≫ inductionUnit X' W h) =
      biproduct.map fun i => X' i ◁ f ▷ X i := by
  have h1 : adjHom X' W (CenterInduction.halfBraiding X' W h) (inductionUnit X' W h) =
      𝟙 (indObj X X' W) := by
    have := adjHom_inductionUnit X' h (CenterInduction.halfBraiding X' W h) (𝟙 (indObj X X' W))
      fun i => by
        rw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
        exact induction_β_hom X' W h (X i) (X' i)
    rwa [Category.comp_id] at this
  refine biproduct.hom_ext' _ _ fun i => ?_
  have h2 : ∀ (U : C) [HasBiproduct (summand X X' U)] (Φ : U ⟶ indObj X X' W),
      biproduct.ι (summand X X' U) i ≫ adjHom X' U (CenterInduction.halfBraiding X' W h) Φ =
        adjComp (CenterInduction.halfBraiding X' W h) Φ (X i) (X' i) := fun U _ Φ => by
    have := iota_adjHom X' h (CenterInduction.halfBraiding X' W h) Φ (X i) (X' i)
    rwa [iota_family] at this
  have h3 := h2 W (inductionUnit X' W h)
  rw [h1, Category.comp_id] at h3
  rw [h2, biproduct.ι_map, h3]
  simp [adjComp]

end Published3

end
