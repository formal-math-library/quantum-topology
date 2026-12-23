/-
Maps from the product of the plane and a surface to the cylinder.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CollarMap

/-!
# Necks in a collar

In a collar of a surface, where everything is a product, a map of the plane is a map from the
product of the plane and the surface to the cylinder over the three-manifold.

## Main results

* `FurtherProofs.PropertyP.planeDeriv_eq_complexMatrix`: holomorphic maps of the plane.
* `FurtherProofs.PropertyP.IsProductCollar.isPlaneAt_plane`: the map to the cylinder is planar.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The derivative of a holomorphic map. -/
theorem planeDeriv_eq_complexMatrix {γ : ℂ → ℂ} {w c : ℂ} (h : HasDerivAt γ c w) :
    planeDeriv γ w = complexMatrix c := by
  rw [planeDeriv, (h.hasFDerivAt.restrictScalars ℝ).fderiv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [complexMatrix]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {a b E : N → ℂ} {J : S × ℝ → N} {r : ℝ} {n : Fin 3 → S → ℝ}
  {u : Fin 3 → (s : S) → TangentSpace (𝓡 2) s} {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {v : N → ℍ[ℝ]}

/-- **Maps of the plane** to the plane of the time and the distance in a collar. -/
theorem IsProductCollar.isPlaneAt_plane (hJ : IsCollar E J r) (h : IsProductCollar J r n u f v a b)
    {γ : ℂ → ℂ} {z : ℂ} (hγ : ContDiffAt ℝ ∞ γ z) (hz : |(γ z).im| < r) (s : S) :
    IsPlaneAt (stableFrame planeFrame n u) (cylinderFrame f) (normalField n s) (planeDeriv γ z)
      (fun p : ℂ × S => ((γ p.1).re, J (p.2, (γ p.1).im))) (z, s) := by
  have h1 := IsPlaneAt.comp (g := fun p : ℂ × S => (γ p.1, p.2)) (x := (z, s))
    (h.isStableFrame.normal_mul_self s) (h.isPlaneAt_chart hJ hz s) (h.isStableFrame.isPlaneAt hγ s)
  rwa [mul_one] at h1

end FurtherProofs.PropertyP
