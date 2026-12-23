import Canon.Lemmas.HigherCat.PathSpaceRetract

/-!
# The minimum and the maximum on the interval

The minimum and the maximum of two simplices of `Δ[1]` are taken vertex by vertex, so they satisfy
the laws of a lattice, with the constant simplices at `0` and `1` as bounds.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {n : SimplexCategoryᵒᵖ}

/-- The constant simplex of the interval at a vertex. -/
abbrev intervalPoint (n : SimplexCategoryᵒᵖ) (i : Fin 2) : (Δ[1] : SSet.{u}).obj n :=
  (Δ[1] : SSet.{u}).map (SimplexCategory.const n.unop ⦋0⦌ 0).op (SSet.stdSimplex.obj₀Equiv.symm i)

/-- Simplices of the interval are equal if they agree at the vertices. -/
theorem interval_ext {x y : (Δ[1] : SSet.{u}).obj n} (h : ∀ i,
    (SSet.stdSimplex.objEquiv x).toOrderHom i = (SSet.stdSimplex.objEquiv y).toOrderHom i) :
    x = y :=
  SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))

/-- The maximum is associative. -/
theorem intervalMax_assoc (x y z : (Δ[1] : SSet.{u}).obj n) :
    intervalMax.app n (intervalMax.app n (x, y), z) =
      intervalMax.app n (x, intervalMax.app n (y, z)) :=
  interval_ext fun _ => max_assoc _ _ _

/-- The maximum absorbs the minimum. -/
theorem intervalMax_intervalMin (x y : (Δ[1] : SSet.{u}).obj n) :
    intervalMax.app n (x, intervalMin.app n (x, y)) = x :=
  interval_ext fun _ => sup_inf_self

/-- The maximum absorbs the minimum on the left. -/
theorem intervalMin_intervalMax (x y : (Δ[1] : SSet.{u}).obj n) :
    intervalMax.app n (intervalMin.app n (x, y), x) = x :=
  interval_ext fun _ => sup_eq_right.2 inf_le_left

/-- The maximum with `0` on the left. -/
theorem intervalMax_zero_left (x : (Δ[1] : SSet.{u}).obj n) :
    intervalMax.app n (intervalPoint n 0, x) = x :=
  interval_ext fun _ => max_eq_right (Fin.zero_le _)

/-- The maximum with `0` on the right. -/
theorem intervalMax_zero_right (x : (Δ[1] : SSet.{u}).obj n) :
    intervalMax.app n (x, intervalPoint n 0) = x :=
  interval_ext fun _ => max_eq_left (Fin.zero_le _)

/-- The maximum with `1` on the left. -/
theorem intervalMax_one_left (x : (Δ[1] : SSet.{u}).obj n) :
    intervalMax.app n (intervalPoint n 1, x) = intervalPoint n 1 :=
  interval_ext fun _ => max_eq_left (Fin.le_last _)

/-- The maximum with `1` on the right. -/
theorem intervalMax_one_right (x : (Δ[1] : SSet.{u}).obj n) :
    intervalMax.app n (x, intervalPoint n 1) = intervalPoint n 1 :=
  interval_ext fun _ => max_eq_right (Fin.le_last _)

/-- The minimum with `0`. -/
theorem intervalMin_zero_right (x : (Δ[1] : SSet.{u}).obj n) :
    intervalMin.app n (x, intervalPoint n 0) = intervalPoint n 0 :=
  interval_ext fun _ => min_eq_right (Fin.zero_le _)

/-- The minimum with `1` on the right. -/
theorem intervalMin_one_right (x : (Δ[1] : SSet.{u}).obj n) :
    intervalMin.app n (x, intervalPoint n 1) = x :=
  interval_ext fun _ => min_eq_left (Fin.le_last _)

/-- The minimum with `1` on the left. -/
theorem intervalMin_one_left (x : (Δ[1] : SSet.{u}).obj n) :
    intervalMin.app n (intervalPoint n 1, x) = x :=
  interval_ext fun _ => min_eq_right (Fin.le_last _)

end HigherCat
