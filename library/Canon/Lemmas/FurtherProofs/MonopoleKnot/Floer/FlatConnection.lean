/-
Flat connections on the determinant line of a spin-c structure and its first Chern class.
-/
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.SeibergWitten.HalfChernIndependence
import Canon.MonopoleFloer.Configuration
import Canon.SeibergWitten.TuraevClass

/-!
# Flat connections and the first Chern class

If the determinant line of the spin-c structure of a vector field has a flat connection, the area
form of the sphere, pulled back by the direction of the field, is exact.  So the first Chern class
vanishes on the fibres of all maps to the circle.

## Main result

* `FurtherProofs.MonopoleKnot.not_hasFlatConnection`: there is no flat connection if the first
  Chern class does not vanish on a fibre.
-/

open scoped Manifold ContDiff
open Set Manifold SeibergWitten MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- **There is no flat connection if the first Chern class is not torsion.** -/
theorem not_hasFlatConnection {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    {o : Manifold.Orientation (𝓡 3) Y} {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {θ : Y → ℂ}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (h1 : ∀ y, ‖θ y‖ = 1)
    (h : IsTuraevClass.degree o he θ u ≠ 0) : ¬ HasFlatConnection he u := by
  rintro ⟨a, ha, h2⟩
  borelize Y
  refine h ?_
  have h3 (k : Fin 3) (x : Y) : areaComponent e (direction he u) (k + 1) (k + 2) x =
      frameCurl he (fun i y => a y i) k x :=
    (sub_eq_zero.1 (congrFun (congrFun h2 x) k)).symm
  rw [IsTuraevClass.degree, integral_wedgeOne_angularForm_halfChernForm o he ho hθ he u hu hu0]
  simp only [h3]
  rw [(integral_sum_mul_frameCurl he (contMDiff_angularForm_frame he hθ) (contMDiff_pi_space.1 ha)
    (frameCurl_angularForm he hθ h1)).2, mul_zero]

end FurtherProofs.MonopoleKnot
