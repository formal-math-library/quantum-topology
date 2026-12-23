/-
A round sphere as a closed curve beside a toric brane.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Curve
import Canon.Lemmas.FurtherProofs.SkeinCount.Unbordered
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.SingularHomology.PuncturedBallEuler
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# A sphere beside a toric brane

## Main definition

* `FurtherProofs.OoguriVafa.roundSphere`: the unit sphere of `ℝ³` as a closed curve in `ℂ³`.
-/

open AlgebraicTopology Set SkeinCount
open scoped Manifold

noncomputable section

namespace FurtherProofs.OoguriVafa

open Canon.Models.RiemannSphereOnePoint in
attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The Riemann sphere is the unit sphere. -/
def sphereHomeomorph : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  onePointEquivSphereOfFinrankEq (by simp)

/-- The unit sphere of `ℝ³`, as a closed curve in `ℂ³`. -/
def roundSphere : BareMap (range ToricDisc.torus) where
  carrier := Unbordered (OnePoint ℂ)
  toFun p := ((sphereHomeomorph p).1 0, (sphereHomeomorph p).1 1, (sphereHomeomorph p).1 2)
  continuous_toFun := by
    have h (k : Fin 3) : Continuous fun p => ((sphereHomeomorph p).1 k : ℂ) :=
      Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ k).comp
        (continuous_subtype_val.comp sphereHomeomorph.continuous))
    exact (h 0).prodMk ((h 1).prodMk (h 2))
  mapsTo_boundary := by
    rw [Unbordered.boundary_eq_empty (S := OnePoint ℂ)]
    exact mapsTo_empty _ _
  isBare p := by
    obtain ⟨q, hq⟩ := exists_ne (show OnePoint ℂ from p)
    refine ⟨q, PreconnectedSpace.connectedComponent_eq_univ p ▸ mem_univ _, fun h => hq ?_⟩
    refine sphereHomeomorph.injective (Subtype.ext (PiLp.ext fun k => ?_))
    have h0 := congrArg (fun x : ℂ × ℂ × ℂ => x.1) h
    have h1 := congrArg (fun x : ℂ × ℂ × ℂ => x.2.1) h
    have h2 := congrArg (fun x : ℂ × ℂ × ℂ => x.2.2) h
    fin_cases k
    exacts [Complex.ofReal_injective h0, Complex.ofReal_injective h1, Complex.ofReal_injective h2]

/-- The sphere has no boundary. -/
theorem boundary_roundSphere : (𝓡∂ 2).boundary roundSphere.carrier = ∅ :=
  Unbordered.boundary_eq_empty (S := OnePoint ℂ)

/-- The sphere has Euler characteristic two. -/
theorem eulerCharacteristic_roundSphere : eulerCharacteristic roundSphere.carrier = 2 :=
  (eulerCharacteristic_eq_of_homeomorph (X := OnePoint ℂ) sphereHomeomorph).trans
    ((hasFiniteEuler_sphere 2).eq.trans (by norm_num))

end FurtherProofs.OoguriVafa
