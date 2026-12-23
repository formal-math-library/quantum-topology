import Canon.Published2.MalcevNeumann.Basic

/-!
# Coefficients of products of Malcev–Neumann series

A constant series multiplies the coefficients of a series; an element of the group moves them.
-/

namespace Published2.MalcevNeumann

variable {G : Type*} [Group G] {r : G → G → Prop} {h : Group.IsBiOrdering r} {k : Type*} [Ring k]

/-- A constant series multiplies each coefficient on the left. -/
@[simp]
theorem coeff_constant_mul (a : k) (x : Series h k) (g : G) :
    (constant h k a * x).coeff g = a * x.coeff g := by
  refine (finsum_eq_single _ 1 fun b hb => ?_).trans ?_
  · exact (congrArg (· * _) (Set.indicator_of_notMem hb fun _ => a)).trans (zero_mul _)
  · rw [inv_one, one_mul]
    exact congrArg (· * _) (Set.indicator_of_mem (Set.mem_singleton (1 : G)) fun _ => a)

/-- An element of the group translates a series. -/
@[simp]
theorem coeff_ofGroup_mul (g : G) (x : Series h k) (g' : G) :
    ((ofGroup h k g : Series h k) * x).coeff g' = x.coeff (g⁻¹ * g') := by
  refine (finsum_eq_single _ g fun b hb => ?_).trans ?_
  · exact (congrArg (· * _) (Set.indicator_of_notMem hb fun _ => (1 : k))).trans (zero_mul _)
  · exact (congrArg (· * x.coeff (g⁻¹ * g')) (Set.indicator_of_mem (Set.mem_singleton g)
      fun _ => (1 : k))).trans (one_mul _)

end Published2.MalcevNeumann
