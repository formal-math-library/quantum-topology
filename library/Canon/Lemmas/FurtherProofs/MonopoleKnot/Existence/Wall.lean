/-
The zero form is off the wall when the Chern class is not torsion.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ExactSlice
import Canon.Lemmas.SeibergWitten.Invariance.WallPath
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsExact
import Canon.MonopoleFloer.Configuration

/-!
# The zero form and the wall

The perturbations of the Seiberg-Witten equations of a closed three-manifold exclude the forms
for which a gauge field of class `L²_1` has the opposite curvature.  The zero form is excluded
exactly when the spin-c structure has a flat gauge field, and by elliptic regularity, in the shape
of the decomposition of Hodge, there is then a smooth one.

## Main result

* `FurtherProofs.MonopoleKnot.zero_mem_restrictedPerturbations`: without smooth flat gauge
  fields the zero form is off the wall.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory SeibergWitten Manifold.FrameHodge

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- **The zero form is off the wall when there is no flat connection.** -/
theorem zero_mem_restrictedPerturbations
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
      ∀ x, u x ≠ 0) (h : ¬ MonopoleFloer.HasFlatConnection he u) (k : ℕ) :
    0 ∈ restrictedPerturbations he u k := by
  have h0 : (0 : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) ∈ closedTwoForms he k := by
    have h1 := frameTwoForm_frameCurl_mem_closedTwoForms he k (β := fun _ _ => 0)
      fun _ => contMDiff_const
    simpa using sub_mem_closedTwoForms h1 h1
  refine ⟨h0, fun hex => h ?_⟩
  rw [exists_reducible_iff_wallCoord he hu.1 hu.2 h0] at hex
  have hn := contMDiff_direction he u hu.1 hu.2
  have hB : wallForm he u 0 = fun x k =>
      areaComponent e (direction he u) (k + 1) (k + 2) x := by
    funext x k
    simp [wallForm]
  obtain ⟨a, ha, hcurl⟩ := FurtherProofs.PropertyP.exists_frameCurl_eq he (B := wallForm he u 0)
    (by
      rw [hB]
      exact contMDiff_pi_space.2 fun k => contMDiff_areaComponent he hn _ _)
    (fun y => by
      rw [hB, codifferential, sum_frameDeriv_areaComponent he hn
        (Filter.Eventually.of_forall fun y => dotProduct_direction_self he u (hu.2 y)), neg_zero])
    fun b hb => hex b hb
  refine ⟨a, ha, funext fun x => funext fun k => ?_⟩
  have h2 := hcurl k x
  rw [hB] at h2
  rw [MonopoleFloer.starCurvature, curvature]
  simp only [areaComponent, frameCurl] at h2
  rw [h2, sub_self]
  rfl

end FurtherProofs.MonopoleKnot
