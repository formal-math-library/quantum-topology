/-
The standard triangle by barycentric coordinates.
-/
import Mathlib.Analysis.Convex.StdSimplex

/-!
# The standard triangle

The surface of a combinatorial map is glued from triangles.  A point of a triangle is given by its
three barycentric coordinates.

## Main results

* `FurtherTheory.MapSurface.exists_swap`: a triangle can be turned over.
* `FurtherTheory.MapSurface.exists_segment`: a segment leads from every point to the third corner.
-/

open Equiv

namespace FurtherTheory.MapSurface

variable {x y : stdSimplex ℝ (Fin 3)}

/-- The barycentric coordinates of a point of a triangle add up to one. -/
theorem sum_coord (x : stdSimplex ℝ (Fin 3)) : x 0 + x 1 + x 2 = 1 :=
  (Fin.sum_univ_three _).symm.trans (stdSimplex.sum_eq_one x)

/-- A point of a triangle is given by two of its coordinates. -/
theorem simplex_ext (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y :=
  DFunLike.ext _ _ (Fin.forall_fin_succ.2 ⟨h0, Fin.forall_fin_two.2
    ⟨h1, show x 2 = y 2 by linarith [sum_coord x, sum_coord y]⟩⟩)

/-- A triangle turned over. -/
theorem forall_swap_iff : (∀ i, y i = x (swap 0 1 i)) ↔ y 0 = x 1 ∧ y 1 = x 0 ∧ y 2 = x 2 :=
  Fin.forall_fin_succ.trans (and_congr_right' Fin.forall_fin_two)

/-- A triangle can be turned over. -/
theorem exists_swap (x : stdSimplex ℝ (Fin 3)) :
    ∃ y : stdSimplex ℝ (Fin 3), ∀ i, y i = x (swap 0 1 i) :=
  ⟨⟨fun i => x (swap 0 1 i), fun _ => stdSimplex.zero_le x _,
    (Equiv.sum_comp (swap 0 1) x).trans (stdSimplex.sum_eq_one x)⟩, fun _ => rfl⟩

/-- From every point of a triangle a segment leads to the third corner. -/
theorem exists_segment (x : stdSimplex ℝ (Fin 3)) : ∃ γ : unitInterval → stdSimplex ℝ (Fin 3),
    Continuous γ ∧ γ 0 = x ∧ γ 1 = stdSimplex.vertex 2 ∧
      ∀ t, γ t 2 = (1 - (t : ℝ)) * x 2 + t := by
  refine ⟨fun t => ⟨(1 - (t : ℝ)) • x.1 + (t : ℝ) • Pi.single 2 1, convex_stdSimplex ℝ _ x.2
    (single_mem_stdSimplex ℝ 2) (by linarith [t.2.2]) t.2.1 (by ring)⟩, by fun_prop, ?_, ?_, ?_⟩
  · exact Subtype.ext (by simp)
  · exact Subtype.ext (by simp)
  · intro t
    show ((1 - (t : ℝ)) • x.1 + (t : ℝ) • Pi.single 2 1 : Fin 3 → ℝ) 2 = _
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, smul_eq_mul,
      mul_one]
    rfl

end FurtherTheory.MapSurface
