import Canon.Lemmas.TensorCat.GradingSupport
import Canon.Published2.Grading.Support

/-!
# The support of a grading

The degrees with a non-zero homogeneous object form a subgroup, by which the category is faithfully
graded. `TensorCat.Grading.degreeSubgroup` is this subgroup for fusion categories graded by finite
groups and `Published2.Grading.support` for tensor categories graded by any group. For fusion
categories graded by finite groups the two agree, and so do the gradings by them.

## Main results

* `Published2.Links.GradingSupport.degreeSubgroup_eq_support`
* `Published2.Links.GradingSupport.toDegreeSubgroup_eq_toSupport`
-/

universe w' w v u

open CategoryTheory TensorCat

namespace Published2.Links.GradingSupport

variable (k : Type w') [Field k] {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] (γ : TensorCat.Grading G C)

/-- For a fusion category graded by a finite group, the subgroup `TensorCat.Grading.degreeSubgroup`
of the degrees of its non-zero homogeneous objects is the support `Published2.Grading.support` of
the grading. -/
theorem degreeSubgroup_eq_support : γ.degreeSubgroup k = Grading.support k γ :=
  rfl

/-- For a fusion category graded by a finite group, the gradings
`TensorCat.Grading.toDegreeSubgroup` and `Published2.Grading.toSupport` by the support are the
same. -/
theorem toDegreeSubgroup_eq_toSupport : γ.toDegreeSubgroup k = Grading.toSupport k γ :=
  rfl

end Published2.Links.GradingSupport
