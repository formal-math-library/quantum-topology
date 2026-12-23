/-
The diagram of genus zero of the three-sphere with analytic data.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.HeegaardFloer.SphereDiagram
import Canon.Lemmas.HeegaardFloer.SphereMetric
import Canon.Lemmas.HeegaardFloer.GenusZeroDiagram.Core

/-!
# The diagram of genus zero of the three-sphere with analytic data

The hemispheres of the unit sphere of `ℝ⁴`, no circle, the Riemann sphere as the equator, the
point `0` as basepoint and the round metric.  The symmetric product is one point.

## Main definitions

* `HeegaardFloer.SphereDiagram.analyticDiagram`: the diagram.
-/

open scoped Manifold ContDiff
open Set Metric Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace HeegaardFloer

namespace SphereDiagram

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- No map from no index has a repetition or meets a marked point. -/
theorem isNearlySymmetric_id (a b : Fin 0 → Set (OnePoint ℂ)) :
    IsNearlySymmetric a b {((0 : ℂ) : OnePoint ℂ)} (∅ : Set (SymmetricProductSpace (OnePoint ℂ) 0))
      SphereMetric.roundMetric fun _ => ContinuousLinearMap.id ℝ (Fin 0 → ℂ) := by
  refine ⟨⟨Set.finite_singleton _, ?_, isOpen_empty, ?_, ?_, disjoint_empty _ |>.symm,
    SphereMetric.roundMetric_mul_I⟩, ⟨fun s _ p v => Subsingleton.elim (α := Fin 0 → ℂ) _ _, ?_⟩,
    fun s _ x hx => hx.elim, fun s _ p _ v w hv => (hv (Subsingleton.elim _ _)).elim⟩
  · rw [show (⋃ k, a k ∪ b k) = (∅ : Set (OnePoint ℂ)) from iUnion_of_empty _]
    exact disjoint_empty _
  · rintro _ ⟨p, hp, rfl⟩
    exact (hp fun k => k.elim0).elim
  · rintro _ ⟨p, ⟨k, -⟩, rfl⟩
    exact k.elim0
  · exact contMDiff_snd.contMDiffOn.congr fun _ _ => rfl

/-- The diagram of genus zero of the three-sphere with analytic data. -/
def analyticDiagram : AnalyticDiagram (Manifold.sphereOrientation 3) where
  genus := 0
  lowerBody := Manifold3.UnknotDiagram.lower
  upperBody := Manifold3.UnknotDiagram.upper
  Surface := OnePoint ℂ
  nonemptySurface := ⟨OnePoint.infty⟩
  inclusion := embed
  lower := fun k => k.elim0
  upper := fun k => k.elim0
  basepoint := ((0 : ℂ) : OnePoint ℂ)
  isDiagram := by
    convert isComplexHeegaardDiagram _ _ using 2
    rename_i i
    fin_cases i
    rfl
  sphere_eq_const u v _ _ _ _ z :=
    (subsingleton_symmetricProduct (OnePoint ℂ)).elim _ _
  marked := {((0 : ℂ) : OnePoint ℂ)}
  nearDiagonal := ∅
  metric := SphereMetric.roundMetric
  exists_isNearlySymmetric := ⟨_, isNearlySymmetric_id _ _⟩
  meetsEveryRegion x hx := by
    refine ⟨_, rfl, ?_⟩
    rw [show (⋃ k : Fin 0, _ ∪ _)ᶜ = (univ : Set (OnePoint ℂ)) from by simp,
      connectedComponentIn_univ]
    exact PreconnectedSpace.connectedComponent_eq_univ x ▸ mem_univ _

end SphereDiagram

end HeegaardFloer
