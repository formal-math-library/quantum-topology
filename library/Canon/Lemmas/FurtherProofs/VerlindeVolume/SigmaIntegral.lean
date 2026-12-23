/-
Integrals of products over a disjoint union of coordinates.
-/
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Products over blocks of coordinates

## Main results

* `FurtherProofs.VerlindeVolume.integral_sigma_prod`: the integral of a product of functions of
  the blocks is the product of the integrals.
-/

open MeasureTheory

namespace FurtherProofs.VerlindeVolume

variable {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)]

/-- Collecting the coordinates in blocks preserves the volume. -/
theorem volume_preserving_piCurry :
    MeasurePreserving (MeasurableEquiv.piCurry fun (j : J) (_ : I j) => ℝ) volume volume := by
  refine MeasurePreserving.symm (MeasurableEquiv.piCurry fun (j : J) (_ : I j) => ℝ).symm
    ⟨(MeasurableEquiv.piCurry fun (j : J) (_ : I j) => ℝ).symm.measurable, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (MeasurableEquiv.measurable _) (MeasurableSet.univ_pi hs)]
  have h : (MeasurableEquiv.piCurry fun (j : J) (_ : I j) => ℝ).symm ⁻¹' Set.univ.pi s =
      Set.univ.pi fun j => Set.univ.pi fun i => s ⟨j, i⟩ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h j i => h ⟨j, i⟩, fun h p => h p.1 p.2⟩
  rw [h, volume_pi_pi, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun j _ => volume_pi_pi _

/-- **The integral of a product of functions of the blocks.** -/
theorem integral_sigma_prod (f : ∀ j, (I j → ℝ) → ℝ) :
    ∫ y : (Σ j, I j) → ℝ, ∏ j, f j (fun i => y ⟨j, i⟩) = ∏ j, ∫ x, f j x := by
  rw [← integral_fintype_prod_volume_eq_prod]
  exact (volume_preserving_piCurry (I := I)).integral_comp'
    (fun x : ∀ j, I j → ℝ => ∏ j, f j (x j))

end FurtherProofs.VerlindeVolume
