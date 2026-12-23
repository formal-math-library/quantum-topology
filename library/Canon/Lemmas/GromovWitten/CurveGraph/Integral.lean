/-
Integration over products of moduli spaces of stable curves.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.Integral

/-!
# Integration over families of stable curves

The curves at the vertices of a graph form a product of moduli spaces of stable curves.

## Main definitions

* `GromovWitten.CurveGraph.integral`: integration over the product.
-/

open AlgebraicTopology FurtherTheory StableNodalCurve

noncomputable section

namespace GromovWitten.CurveGraph

variable {V : Type} {N : ℕ}

/-- **Integration over a product of moduli spaces** whose factors are numbered by `e`: the integral
of a cross product of classes is the product of their integrals. -/
def integral (e : Fin N ≃ V) (g n : V → ℕ) : ComplexCohomology (∀ v, Moduli (g v) (n v)) →ₗ[ℂ] ℂ :=
  DeligneMumford.productIntegral (fun i => g (e i)) (fun i => n (e i)) ∘ₗ
    (ComplexCohomology.pullback (Homeomorph.piCongrLeft (Y := fun v => Moduli (g v) (n v)) e :
      C(_, _))).toLinearMap

/-- The integral if the vertices are numbers. -/
theorem integral_refl (g n : Fin N → ℕ) :
    integral (.refl _) g n = DeligneMumford.productIntegral g n := by
  refine LinearMap.ext fun x => congrArg (DeligneMumford.productIntegral g n) ?_
  refine Eq.trans ?_ (DFunLike.congr_fun (singularCohomologyRingMap_id ℂ) x)
  refine congrArg (ComplexCohomology.pullback · x) (ContinuousMap.ext fun y => funext fun v => ?_)
  exact Equiv.piCongrLeft_apply_apply (fun v => Moduli (g v) (n v)) (.refl _) y v

end GromovWitten.CurveGraph
