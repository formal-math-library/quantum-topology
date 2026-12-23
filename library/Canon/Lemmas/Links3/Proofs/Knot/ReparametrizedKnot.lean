import Canon.Lemmas.Links3.Proofs.Knot.Reparametrization
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.WindowFamily

/-!
# Reparametrized knots

`Canon.Knot.reparam` runs a knot of period one through another parameter of the circle `ℝ / ℤ`; the
official `Published3.reparametrizedLink` does this for links of period `2π` and the circle
`ℝ / 2πℤ`.  The change of parameter `t ↦ 2πt` turns one into the other.
-/

noncomputable section

open scoped Manifold

namespace Published3.Links.Reparametrization

/-- **Reparametrized knots.**  Running a knot of period one through another parameter is the
official change of parametrization of the knot of period `2π`. -/
theorem reparam_agreement (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Canon.CircleReparam) :
    (reparametrizedLink K (fun _ => lift h) (fun _ => contDiff_lift h)
      (fun _ => deriv_lift_pos h) fun _ => lift_add_two_pi h).toPeriodOneKnot =
      K.toPeriodOneKnot.reparam h := by
  refine Subtype.ext ((reparamComponents_toPeriodOne K fun _ => h).symm.trans ?_)
  refine (Canon.Link.mk.injEq ..).mpr ⟨rfl, heq_of_eq (funext₂ fun (i : Fin 1) t => ?_)⟩
  obtain rfl := Subsingleton.elim i 0
  rfl

end Published3.Links.Reparametrization
