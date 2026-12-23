/-
Isotopic sl2 foams evaluate equally.
-/
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Kills

/-!
# Isotopic foams evaluate equally

The moves of an isotopy of `sl_2` foams are local relations: both sides evaluate equally however
they are closed off.

## Main result

* `FoamCat.Sl2.IsotopyRelation.localRelation`.
-/

open PresentedBicategory

namespace FoamCat.Sl2.IsotopyRelation

variable {m : ℕ} {x : Option (Labels m)} {u v : List (Rung m)} {ρ : Cell m}

/-- The two ends of a placed closing and opening, with the ends given. -/
theorem mergeSplit_mem_of_eq {a : Step m} {s t : List (Rung m)}
    (hs : u ++ [.single a, .single a] ++ v = s) (ht : u ++ [.single a, .single a] ++ v = t) :
    mergeSplit x u a v ∈ foamCells x s t :=
  hs ▸ ht ▸ mergeSplit_mem_cells u a v

/-- Both sides of a move are combinations of foams between its two ladders. -/
theorem mem_foamCells (h : IsotopyRelation x u v ρ) : ρ ∈ foamCells x u v := by
  cases h with
  | interchange p q mid =>
    exact sub_mem
      (mul_mem_cells (foamCell_mem_of_eq (by simp) rfl) (foamCell_mem_of_eq (by simp) (by simp)))
      (mul_mem_cells (foamCell_mem_of_eq (by simp) rfl) (foamCell_mem_of_eq (by simp) (by simp)))
  | zigzag_left a =>
    exact sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl)
      (foamCell_mem_of_eq (by simp [Step.reverse_reverse]) rfl)) (one_mem_cells _ _)
  | zigzag_right a =>
    exact sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl)
      (foamCell_mem_of_eq (by simp [Step.reverse_reverse]) rfl)) (one_mem_cells _ _)
  | param_past r => exact sub_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl)
  | rungDot_create a =>
    exact sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
      (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
  | dot_past r j _ _ => exact sub_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl)
  | dot_source a _ _ _ => exact sub_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl)
  | dot_target a _ _ _ => exact sub_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl)
  | exchange_rotate a b _ =>
    exact sub_mem (mul_mem_cells (mul_mem_cells (foamCell_mem_of_eq rfl rfl)
      (foamCell_mem_of_eq (by simp [Step.reverse_reverse]) rfl)) (foamCell_mem_of_eq rfl rfl))
      (foamCell_mem_of_eq rfl rfl)
  | mergeSplit_rotate a =>
    exact sub_mem (mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells
      (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq (by simp [Step.reverse_reverse]) rfl))
      (mergeSplit_mem_of_eq (by simp [Step.reverse_reverse]) rfl)) (foamCell_mem_of_eq rfl rfl))
      (foamCell_mem_of_eq rfl rfl)) (mergeSplit_mem_of_eq rfl rfl)
  | exchange_inverse a b _ _ =>
    exact sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
      (one_mem_cells _ _)
  | pass_triple a b c _ _ _ _ =>
    exact sub_mem
      (mul_mem_cells (mul_mem_cells (pass_mem_cells _ _ rfl rfl) (pass_mem_cells _ _ rfl rfl))
        (pass_mem_cells _ _ rfl rfl))
      (mul_mem_cells (mul_mem_cells (pass_mem_cells _ _ rfl rfl) (pass_mem_cells _ _ rfl rfl))
        (pass_mem_cells _ _ rfl rfl))
  | detour a _ _ _ _ =>
    exact sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
      (one_mem_cells _ _)
  | detour_inverse a _ _ _ _ =>
    exact sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
      (one_mem_cells _ _)
  | dot_exchange_left a b _ =>
    exact sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
      (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
  | dot_exchange_right a b _ =>
    exact sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
      (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))

/-- **Isotopic foams evaluate equally**: over the integers every move of an isotopy is a local
relation. -/
theorem localRelation (h : IsotopyRelation x u v ρ) : LocalRelation x u v ρ :=
  ⟨ρ, h.mem_foamCells, h.homogeneous, fun _ hs =>
    (Colouring.evaluation_eq_zero_iff Colouring.genericVar_ne h.mem_foamCells hs).2
      (Colouring.pathOp_isotopy Colouring.genericVar_ne h hs),
    FurtherTheory.PresentedBaseChange.toRing_int ρ⟩

end FoamCat.Sl2.IsotopyRelation
