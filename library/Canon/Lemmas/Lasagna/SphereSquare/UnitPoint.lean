/-
The direction of a pair of complex numbers as a point of the three-sphere.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Coordinates

/-!
# The unit point of a pair of complex numbers

## Main results

* `Lasagna.SphereSquare.coe_unitPoint_eq`: the vector of `unitPoint`.
* `Lasagna.SphereSquare.contMDiffOn_unitPoint`: `unitPoint` is smooth off the origin.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function

noncomputable section

namespace Lasagna.SphereSquare

/-- Four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The vector of `unitPoint`. -/
theorem coe_unitPoint_eq {z : ℂ × ℂ} (hz : z ≠ 0) :
    (unitPoint z : E4) = ‖complexCoords.symm z‖⁻¹ • complexCoords.symm z := by
  simp [unitPoint, hz]

/-- `unitPoint` is smooth off the origin. -/
theorem contMDiffOn_unitPoint :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓡 3) ∞ unitPoint {z | z ≠ 0} := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  intro z hz
  refine ContMDiffAt.contMDiffWithinAt ?_
  let U : TopologicalSpace.Opens (ℂ × ℂ) := ⟨{z | z ≠ 0}, isOpen_ne⟩
  have hg : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓡 3) ∞ (fun w : U => unitPoint w) := by
    refine ContMDiff.codRestrict_sphere (f := fun w : U => (unitPoint (w : ℂ × ℂ) : E4)) ?_
      fun w => (unitPoint _).2
    intro w
    rw [show (fun w : U => (unitPoint (w : ℂ × ℂ) : E4)) =
      fun w : U => ‖complexCoords.symm (w : ℂ × ℂ)‖⁻¹ • complexCoords.symm (w : ℂ × ℂ) from
      funext fun w => coe_unitPoint_eq w.2]
    refine (contMDiffAt_subtype_iff (f := fun v : ℂ × ℂ =>
      ‖complexCoords.symm v‖⁻¹ • complexCoords.symm v)).2 (ContDiffAt.contMDiffAt ?_)
    have h0 : complexCoords.symm (w : ℂ × ℂ) ≠ 0 := fun h =>
      w.2 (complexCoords.symm.map_eq_zero_iff.1 h)
    exact ((complexCoords.symm.contDiff.contDiffAt.norm ℝ h0).inv (norm_ne_zero_iff.2 h0)).smul
      complexCoords.symm.contDiff.contDiffAt
  exact contMDiffAt_subtype_iff.1 (hg ⟨z, hz⟩)

end Lasagna.SphereSquare

end
