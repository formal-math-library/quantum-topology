/-
Elements of knot groups given by curves of slope p/q in the proofs.
-/
import Canon.Bridge.Proofs.Knot.Tame
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeFillingGroup
import Canon.Published3.Knot.PeripheralCurve

/-!
# Classes of curves of slope `p/q`

The proofs take the class of the curve `p μ + q λ` on the boundary torus of a tube in the group of
the complement of its core, `Canon.IsTube.slopeLoopClass`.  A tube of the proofs is an official tube
of its core, and the class is the official one, `Published3.peripheralElement`, at the point
`(1, 1)` of the torus.

## Main statement

* `Published2.Links.Tube.slopeLoopClass_eq_peripheralElement`
-/

open scoped unitInterval

namespace Published2.Links.Tube

/-- The straight loop of the torus with the exponents `p` and `q` in the proofs, as the class of a
path. -/
private theorem torusBaseClass_eq (p q : ℤ) (γ : Path (1 : Circle × Circle) 1)
    (hγ : ∀ t : I, γ t = Canon.torusCurve p q (Canon.circlePath t)) :
    Canon.torusBaseClass p q = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
  rw [Canon.torusBaseClass, FundamentalGroup.mapOfEq_apply]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => (hγ t).symm))

/-- For every tube `τ` of the proofs and all integers `p` and `q`, the class of the curve
`p μ + q λ` in the group of the complement of the core is the official class of this curve. -/
theorem slopeLoopClass_eq_peripheralElement {X : Type*} [TopologicalSpace X]
    {τ : Canon.SolidTorus → X} (hτ : Canon.IsTube τ) (p q : ℤ) :
    hτ.slopeLoopClass p q =
      Published3.peripheralElement (Knot.isTube_of_isTube hτ) 1 p q := by
  let γ : Path (1 : Circle × Circle) 1 :=
    { toFun t := (1 * Circle.exp (2 * Real.pi * (q * t)), 1 * Circle.exp (2 * Real.pi * (p * t)))
      source' := by simp
      target' := by
        have e (n : ℤ) : Circle.exp (2 * Real.pi * n) = 1 := Circle.exp_eq_one.2 ⟨n, by ring⟩
        simp [e] }
  have hγ (t : I) : γ t = Canon.torusCurve p q (Canon.circlePath t) := by
    have e (n : ℤ) : Circle.exp (2 * Real.pi * (n * t)) = Circle.exp (2 * Real.pi * t) ^ n := by
      rw [← Circle.exp_intCast_mul]
      ring_nf
    simp [γ, e, Canon.torusCurve, Canon.circlePath]
  rw [Canon.IsTube.slopeLoopClass, torusBaseClass_eq p q γ hγ, FundamentalGroup.mapOfEq_apply]
  rfl

end Published2.Links.Tube
