import Canon.Lemmas.Links3.Proofs.Knot.Meridian
import Canon.Other.Proofs.Knot.PeripheralSystem
import Canon.Published3.Knot.PeripheralCurve

/-!
# The curves on the boundary torus of a tube

A tube in the sense of `Canon.IsTube` is an official tube of its core. The classes of the curves
that wind `a` times round the meridian and `b` times along the tube are the official peripheral
elements, and the longitude of the tube is the official peripheral loop with `a = 0` and `b = 1`.

## Main results

* `Published3.Links.peripheralClass_eq_peripheralElement`
* `Published3.Links.longitudeLoop_exp`
* `Published3.Links.longitudeClass_eq_peripheralElement`
-/

open Canon Topology

namespace Published3.Links

variable {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X} (hτ : Canon.IsTube τ)

/-- **The classes of the curves on the boundary torus agree**, for every point `p` of the torus and
all winding numbers `a` and `b`. -/
theorem peripheralClass_eq_peripheralElement (p : Torus) (a b : ℤ) :
    hτ.peripheralClass p a b = peripheralElement (isTube_tubeCore hτ) p a b := by
  refine (FundamentalGroup.mapOfEq_apply _ _ _).trans ?_
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => Subtype.ext ?_))
  change τ (SolidTorus.boundaryMap (p * torusCurve a b (Circle.exp (2 * Real.pi * t)))) =
    τ (SolidTorus.boundaryMap (p.1 * Circle.exp (2 * Real.pi * (b * t)),
      p.2 * Circle.exp (2 * Real.pi * (a * t))))
  have e (n : ℤ) : Circle.exp (2 * Real.pi * t) ^ n = Circle.exp (2 * Real.pi * (n * t)) := by
    rw [← Circle.exp_intCast_mul]
    ring_nf
  rw [← e, ← e]
  rfl

/-- **The longitude of a tube**, run once anticlockwise, is the official peripheral loop that winds
once along the tube. -/
theorem longitudeLoop_exp (t : unitInterval) :
    hτ.longitudeLoop (Circle.exp (2 * Real.pi * t)) =
      peripheralLoop (isTube_tubeCore hτ) (1, 1) 0 1 t := by
  refine Subtype.ext (congrArg τ ?_)
  simp [SolidTorus.boundaryMap, Knot.torusInclusion]

/-- **The class of the longitude of a tube** is the official peripheral element that winds once
along the tube. -/
theorem longitudeClass_eq_peripheralElement :
    hτ.longitudeClass = peripheralElement (isTube_tubeCore hτ) (1, 1) 0 1 :=
  congrArg (fun γ => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
    (Path.ext (funext (longitudeLoop_exp hτ)))

end Published3.Links
