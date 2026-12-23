/-
The filtered complex with one generator.
-/
import Canon.GridConcordance.FilteredComplex

/-!
# The filtered complex with one generator

`GridConcordance.FilteredComplex.point M A` has one generator, of Maslov grading `M` and level
`A`, and the zero differential.
-/

namespace GridConcordance

namespace FilteredComplex

/-- The filtered complex with one generator, of Maslov grading `M` and level `A`, and the zero
differential. -/
noncomputable abbrev point (M A : ℤ) : FilteredComplex where
  Generator := Unit
  finite_generator := inferInstance
  maslov _ := M
  level _ := A
  d := 0
  d_comp_d := LinearMap.zero_comp _
  maslov_of_mem_support x y hy := by simp at hy
  level_le_of_mem_support x y hy := by simp at hy

/-- An element of the level `m` of a one-generator complex of level `A > m` is zero. -/
theorem eq_zero_of_mem_point_filtration {M A m : ℤ} {v : (point M A).Generator →₀ ZMod 2}
    (hv : v ∈ (point M A).filtration m) (h : m < A) : v = 0 := by
  refine Finsupp.ext fun x => ?_
  rw [Finsupp.zero_apply]
  by_contra hx
  have h' : A ≤ m := (Finsupp.mem_supported _ v).1 hv (Finsupp.mem_support_iff.2 hx)
  omega

/-- An element of the grading `e` of a one-generator complex of grading `M ≠ e` is zero. -/
theorem eq_zero_of_mem_point_grading {M A e : ℤ} {v : (point M A).Generator →₀ ZMod 2}
    (hv : v ∈ (point M A).grading e) (h : M ≠ e) : v = 0 := by
  refine Finsupp.ext fun x => ?_
  rw [Finsupp.zero_apply]
  by_contra hx
  exact h ((Finsupp.mem_supported _ v).1 hv (Finsupp.mem_support_iff.2 hx))

/-- The generator of a one-generator complex lies in its level. -/
theorem single_mem_point_filtration (M A : ℤ) :
    (Finsupp.single () 1 : (point M A).Generator →₀ ZMod 2) ∈ (point M A).filtration A :=
  Finsupp.single_mem_supported _ _ (Set.mem_ofPred.2 (le_refl A))

end FilteredComplex

end GridConcordance
