/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.Limits.DiagramSwap

/-!
# The exchange of arguments is natural

The exchange of the two arguments of a diagram of diagrams is natural in the target and in both
shapes.

## Main results

* `InfinityCat.map_map_comp_diagramSwap`, `InfinityCat.pre_comp_diagramSwap`,
  `InfinityCat.map_pre_comp_diagramSwap`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed (uncurry pre)

noncomputable section

namespace InfinityCat

variable {A A' B B' S S' Z : SSet.{u}}

instance isIso_diagramSwap : IsIso (diagramSwap A B S) :=
  ⟨diagramSwap B A S, diagramSwap_comp_diagramSwap, diagramSwap_comp_diagramSwap⟩

/-- The map of two variables of a family of diagrams after the exchange. -/
theorem uncurry_uncurry_comp_diagramSwap (g : Z ⟶ (ihom A).obj ((ihom B).obj S)) :
    uncurry (uncurry (g ≫ diagramSwap A B S)) =
      lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ uncurry (uncurry g) := by
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    uncurry_uncurry_diagramSwap, MonoidalClosed.uncurry_eq (uncurry g), MonoidalClosed.uncurry_eq g]
  ext d ⟨a, b, z⟩
  rfl

/-- The exchange is natural in the target. -/
theorem map_map_comp_diagramSwap (f : S ⟶ S') :
    (ihom A).map ((ihom B).map f) ≫ diagramSwap A B S' =
      diagramSwap A B S ≫ (ihom B).map ((ihom A).map f) := by
  refine MonoidalClosed.uncurry_injective (MonoidalClosed.uncurry_injective ?_)
  rw [uncurry_uncurry_comp_diagramSwap, MonoidalClosed.uncurry_natural_right,
    MonoidalClosed.uncurry_natural_right, uncurry_uncurry_diagramSwap,
    ← Category.id_comp ((ihom A).map ((ihom B).map f)), MonoidalClosed.uncurry_natural_right,
    MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_id_eq_ev,
    MonoidalClosed.uncurry_eq]
  ext d ⟨a, b, z⟩
  rfl

/-- The exchange is natural in the first shape. -/
theorem pre_comp_diagramSwap (a : A' ⟶ A) : (pre a).app ((ihom B).obj S) ≫ diagramSwap A' B S =
    diagramSwap A B S ≫ (ihom B).map ((pre a).app S) := by
  refine MonoidalClosed.uncurry_injective (MonoidalClosed.uncurry_injective ?_)
  rw [uncurry_uncurry_comp_diagramSwap, MonoidalClosed.uncurry_natural_right,
    MonoidalClosed.uncurry_pre_app, uncurry_uncurry_diagramSwap, MonoidalClosed.uncurry_pre,
    MonoidalClosed.uncurry_eq]
  ext d ⟨a, b, z⟩
  rfl

/-- The exchange is natural in the second shape. -/
theorem map_pre_comp_diagramSwap (b : B' ⟶ B) : (ihom A).map ((pre b).app S) ≫ diagramSwap A B' S =
    diagramSwap A B S ≫ (pre b).app ((ihom A).obj S) := by
  rw [← cancel_mono (diagramSwap B' A S), Category.assoc, diagramSwap_comp_diagramSwap,
    Category.comp_id, Category.assoc, pre_comp_diagramSwap, diagramSwap_comp_diagramSwap_assoc]

end InfinityCat

end
