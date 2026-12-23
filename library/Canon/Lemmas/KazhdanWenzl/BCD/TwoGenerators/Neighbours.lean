/-
The number of neighbours of a label from the squares of two self-dual objects.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Labelled
import Canon.Lemmas.KazhdanWenzl.BCD.TensorSquare

/-!
# The number of neighbours of a label

* `TubaWenzl.HasThreeSummandSquare.finrank_hom_square`: the morphisms between the squares of two
  self-dual objects, counted by the common summands.

Let the simple objects of a semisimple braided tensor category be labelled under the one-box rule.

* `TubaWenzl.IsBoxRuleLabelling.finrank_hom_square_eq_card`: the object `y` of a label with `m`
  neighbours has `m` as the dimension of the morphisms from `y ⊗ y` to the square of the object of
  one box.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory TensorCat Module

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C]

/-- The morphisms between two squares with three summands, counted by the common summands. -/
theorem HasThreeSummandSquare.finrank_hom_square [IsSemisimple C] {X A B Y A' B' : C}
    (h : HasThreeSummandSquare X A B) (h' : HasThreeSummandSquare Y A' B') :
    finrank k (Y ⊗ Y ⟶ X ⊗ X) = 1 + finrank k (A ⟶ A') + finrank k (A ⟶ B') +
      finrank k (B ⟶ A') + finrank k (B ⟶ B') := by
  have := h.simple_left
  have := h.simple_right
  have := h'.simple_left
  have := h'.simple_right
  have : Simple (𝟙_ C) := TensorCat.simple_unit k
  rw [h.finrank_hom k, finrank_hom_symm k _ (𝟙_ C), finrank_hom_symm k _ A, finrank_hom_symm k _ B,
    h'.finrank_hom k, h'.finrank_hom k, h'.finrank_hom k, finrank_end_simple,
    finrank_hom_simple_eq_zero k h'.unit_left, finrank_hom_simple_eq_zero k h'.unit_right,
    finrank_hom_symm k A (𝟙_ C), finrank_hom_simple_eq_zero k h.unit_left,
    finrank_hom_symm k B (𝟙_ C), finrank_hom_simple_eq_zero k h.unit_right]
  ring

/-- The number of neighbours of the label of a self-dual object. -/
theorem IsBoxRuleLabelling.finrank_hom_square_eq_card [BraidedCategory C] {S : Set YoungDiagram}
    {X : YoungDiagram → C} (h : IsBoxRuleLabelling S X) {lam : YoungDiagram} (hl : lam ∈ S) {y : C}
    (e : y ≅ X lam) [ExactPairing y y] :
    finrank k (y ⊗ y ⟶ X oneBox ⊗ X oneBox) = Fintype.card (BoxNbr S lam) := by
  let i : (X oneBox ⊗ X oneBox) ⊗ y ≅ (X lam ⊗ X oneBox) ⊗ X oneBox :=
    (β_ _ _) ≪≫ whiskerRightIso e _ ≪≫ (α_ _ _ _).symm
  rw [finrank_hom_tensor_right k _ y y, (Linear.homCongr k e i).finrank_eq,
    finrank_hom_box_box k h hl hl, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun ν => and_iff_left_of_imp fun h => h.2.symm)

end TubaWenzl
