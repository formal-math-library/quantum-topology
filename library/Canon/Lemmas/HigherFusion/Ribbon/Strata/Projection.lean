import Canon.Lemmas.HigherFusion.Ribbon.Strata.TotalSpace
import Canon.Lemmas.HigherFusion.Ribbon.Strata.UnzippedSimplex

/-!
# The projection of the total space to the simplex

The total space of a bundle over the simplex maps continuously to the simplex.

## Main definitions

* `HigherFusion.Region.SimplexBundle.base`: the projection.
-/

noncomputable section

namespace HigherFusion.Region.SimplexBundle

variable {P : ParameterSpace} {n : ℕ} {B : SimplexBundle P n} {j : Fin (n + 1)}

/-- The projection of the total space to the parameters and the simplex. -/
def base (z : B.TotalSpace) : P.Point × stdSimplex ℝ (Fin (n + 1)) :=
  (z.2.1.2.1, cubeStratum z.1 ⟨z.2.1.2.2, z.2.2.2⟩)

/-- The projection on the resolutions. -/
theorem base_toTotal (x : B.U j) :
    base (toTotal x) = (x.1.2.1, simplexPoint j ⟨x.1.2.2, (B.subset j x x.2).2⟩) := by
  obtain ⟨i, h, hg⟩ := exists_toResolution x
  rw [toTotal_eq h hg]
  refine Prod.ext rfl (Subtype.ext (funext fun k => ?_))
  have e := mass_lower h.1 h.2
  exact congrArg₂ (· - ·) (congrFun e k) (congrFun e (k + 1))

/-- The projection of the total space is continuous. -/
theorem continuous_base : Continuous (base : B.TotalSpace → _) := by
  refine continuous_totalSpace_iff.2 fun j => ?_
  simp only [base_toTotal]
  refine Continuous.prodMk (by fun_prop) ((continuous_simplexPoint j).comp' ?_)
  exact Continuous.subtype_mk (by fun_prop) _

end HigherFusion.Region.SimplexBundle

end
