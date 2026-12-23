/-
Crossings of pairs of strands at levels, for the strands and the levels in the other order.
-/
import Canon.Lemmas.FurtherTheory.FockRosly.HandleCrossing

/-!
# Pairs of strands in the other order

Two pairs of strands at levels cross in the same way before and after the strands of each pair have
crossed, and the inverse braiding crosses them as the braiding does at the opposite levels.

## Main results

* `FurtherNotions.FockRosly.pairCrossing_swap`
* `FurtherNotions.FockRosly.inversePairCrossing_toDual`
-/

open CategoryTheory MonoidalCategory BraidedCategory FurtherTheory.FockRosly

namespace FurtherNotions.FockRosly

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {L : Type*}
  [LinearOrder L]

/-- The crossing of the two strands of a pair slides past another pair. -/
theorem slides_pair {p q : L × L} (h : IsApart p q) (a b c d : C) :
    Slides (levelBraiding p.1 p.2 a b).hom (pairCrossing p q a b c d)
      (pairCrossing p.swap q b a c d) :=
  .third (slides_levelBraiding_three h.1 h.2.2.1 a b c)
    (slides_levelBraiding_three h.2.1 h.2.2.2 a b d)

/-- A map of the second strand of a pair slides past another pair. -/
theorem slides_second {b b' : C} (f : b ⟶ b') (p q : L × L) (a c d : C) :
    Slides (a ◁ f) (pairCrossing p q a b c d) (pairCrossing p q a b' c d) :=
  .whiskerLeft _ (.tensor_strand (slides_levelBraiding f _ _ c) (slides_levelBraiding f _ _ d))

/-- The crossing of two pairs is natural in both when it is natural in each. -/
theorem tensorHom_comp_pairCrossing {p p' q q' : L × L} (h : IsApart p' q) (h' : IsApart p' q')
    {a b c d a' b' c' d' : C} {f : a ⊗ b ⟶ a' ⊗ b'} {g : c ⊗ d ⟶ c' ⊗ d'}
    (hf : Slides f (pairCrossing p q a b c d) (pairCrossing p' q a' b' c d))
    (hg : Slides g (pairCrossing q p' c d a' b') (pairCrossing q' p' c' d' a' b')) :
    (f ⊗ₘ g) ≫ (pairCrossing p' q' a' b' c' d').hom = (pairCrossing p q a b c d).hom ≫ (g ⊗ₘ f) := by
  unfold Slides at hf hg
  rw [← pairCrossing_symm h, ← pairCrossing_symm h', Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq,
    Category.assoc, Iso.eq_inv_comp] at hg
  rw [MonoidalCategory.tensorHom_def, Category.assoc, ← hg, reassoc_of% hf, tensorHom_def']

/-- Pairs of strands at levels cross in the same way before and after the strands of each pair have
crossed. -/
theorem pairCrossing_swap {p q : L × L} (h : IsApart p q) (a b c d : C) :
    ((levelBraiding p.1 p.2 a b).hom ⊗ₘ (levelBraiding q.1 q.2 c d).hom) ≫
        (pairCrossing p.swap q.swap b a d c).hom =
      (pairCrossing p q a b c d).hom ≫
        ((levelBraiding q.1 q.2 c d).hom ⊗ₘ (levelBraiding p.1 p.2 a b).hom) :=
  tensorHom_comp_pairCrossing ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩ ⟨h.2.2.2, h.2.2.1, h.2.1, h.1⟩
    (slides_pair h a b c d)
    (slides_pair ⟨h.2.2.1.symm, h.1.symm, h.2.2.2.symm, h.2.1.symm⟩ c d b a)

/-- The inverse braiding crosses strands at levels as the braiding does at the opposite levels. -/
theorem levelBraiding_toDual {p q : L} (h : p ≠ q) (X Y : C) :
    @levelBraiding C _ _ (reverseBraiding C) Lᵒᵈ _ (.toDual p) (.toDual q) X Y =
      levelBraiding p q X Y := by
  rcases h.lt_or_gt with h | h
  · rw [levelBraiding_of_gt h, @levelBraiding_of_lt C _ _ (reverseBraiding C) Lᵒᵈ _ (.toDual p)
      (.toDual q) h]
    rfl
  · rw [levelBraiding_of_lt h, @levelBraiding_of_gt C _ _ (reverseBraiding C) Lᵒᵈ _ (.toDual p)
      (.toDual q) h]
    rfl

/-- The inverse braiding crosses pairs at levels as the braiding does at the opposite levels. -/
theorem inversePairCrossing_toDual {p q : L × L} (h : IsApart p q) (a b c d : C) :
    inversePairCrossing a b c d (OrderDual.toDual p.1, OrderDual.toDual p.2)
      (OrderDual.toDual q.1, OrderDual.toDual q.2) = pairCrossing p q a b c d := by
  unfold inversePairCrossing pairCrossing
  rw [levelBraiding_toDual h.1, levelBraiding_toDual h.2.1, levelBraiding_toDual h.2.2.1,
    levelBraiding_toDual h.2.2.2]

end FurtherNotions.FockRosly
