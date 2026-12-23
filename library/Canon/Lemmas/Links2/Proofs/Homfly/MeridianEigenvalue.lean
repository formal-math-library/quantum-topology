import Canon.Lemmas.Homfly.MeridianIndependence
import Canon.Published2.MeridianMap

/-!
# Eigenvalues of the meridian map

In the Homfly skein with a framing parameter `x` the proofs take the factor by which a circle around
the closure of the block of a Young diagram multiplies it. It is the official eigenvalue of the
meridian map for this diagram and the empty one, times the power of `x` of twice the number of
cells, which is `1` when `x = 1`.
-/

namespace Published2.Links.Homfly

variable {K : Type*} [Field K]

/-- **Eigenvalues of the meridian map agree.** For all parameters and all Young diagrams, the factor
of a circle around a block is the official eigenvalue with empty second diagram, times the power of
the framing parameter that belongs to the number of cells. -/
theorem circleEigen_eq (x v s : Kˣ) (μ : YoungDiagram) :
    Homfly.circleEigen x v s μ = (x : K) ^ (2 * μ.card) * MeridianMap.eigenvalue v s μ ⊥ := by
  have h : HeckeAlgebraB.ContentRep.shapeSum (s ^ 2) μ =
      ∑ c ∈ μ.cells, (s : K) ^ (2 * ((c.2 : ℤ) - c.1)) :=
    Finset.sum_congr rfl fun c _ => by
      rw [HeckeAlgebraB.ContentRep.zp, ← zpow_natCast, ← zpow_mul, Units.val_zpow_eq_zpow_val]
      rfl
  rw [Homfly.circleEigen, MeridianMap.eigenvalue, h, Homfly.circleValue, YoungDiagram.cells_bot,
    Finset.sum_empty]
  ring

end Published2.Links.Homfly
