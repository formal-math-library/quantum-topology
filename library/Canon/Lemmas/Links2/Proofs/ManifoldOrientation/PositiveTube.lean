/-
Tube maps that preserve orientation at a point of their axis: the two notions agree.
-/
import Canon.Lemmas.Links2.Proofs.Manifold.StandardOrientation
import Canon.Lemmas.Links2.Proofs.ManifoldOrientation.PreservesAt
import Canon.Other.Proofs.Lemmas.Manifold.Disc.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreTube

/-!
# Positive tube maps

`Canon.IsPositiveTubeAt o Φ x` says of a continuous map `Φ : ℝ × ℂ → M` to an oriented 3-manifold
that, read in the chart at `Φ (x, 0)` and in the coordinates of space, it has an invertible
derivative at the point `(x, 0)` of the axis that takes the standard frame to a positive one.  This
is the official condition that the map preserves orientation at this point.

## Main results

* `Published2.Links.ManifoldOrientation.isPositiveTubeAt_iff`
-/

open Function Module Set
open scoped Manifold Topology

namespace Published2.Links.ManifoldOrientation

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- For a continuous map from space to a 3-manifold, the differential at a point is the derivative
in the chart at its value. -/
theorem hasMFDerivAt_iff_hasFDerivAt {f : EuclideanSpace ℝ (Fin 3) → M} (hf : Continuous f)
    (p : EuclideanSpace ℝ (Fin 3))
    (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    HasMFDerivAt (𝓡 3) (𝓡 3) f p L ↔ HasFDerivAt (extChartAt (𝓡 3) (f p) ∘ f) L p := by
  have h : HasMFDerivAt (𝓡 3) (𝓡 3) f p L ↔ ContinuousAt f p ∧
      HasFDerivWithinAt (extChartAt (𝓡 3) (f p) ∘ f) L univ p := by
    refine and_congr_right fun _ => ?_
    simp only [writtenInExtChartAt, chartAt_self_eq, mfld_simps]
    exact Iff.rfl
  rw [h, hasFDerivWithinAt_univ]
  exact and_iff_right hf.continuousAt

variable [IsManifold (𝓡 3) 1 M]

/-- A continuous map from space to an oriented 3-manifold preserves orientation at a point exactly
when its derivative there, in the chart at its value, is invertible and takes the standard frame to
a positive one. -/
theorem preservesOrientationAt_standard_iff (o : Canon.ManifoldOrientation (𝓡 3) M)
    {f : EuclideanSpace ℝ (Fin 3) → M} (hf : Continuous f) (p : EuclideanSpace ℝ (Fin 3)) :
    Canon.PreservesOrientationAt (Canon.standardOrientation 3) o f p ↔
      ∃ L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
        HasFDerivAt (extChartAt (𝓡 3) (f p) ∘ f)
          (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) p ∧
        Canon.IsPositiveFrame (o.orient (f p)) fun k =>
          L (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) 1) := by
  constructor
  · intro h
    have hbij : Bijective (Canon.differential (𝓡 3) (𝓡 3) f p) :=
      Canon.PreservesOrientation.bijective h
    have hmd : MDifferentiableAt (𝓡 3) (𝓡 3) f p := by
      by_contra hn
      have h0 : Canon.differential (𝓡 3) (𝓡 3) f p = 0 := mfderiv_zero_of_not_mdifferentiableAt hn
      obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 3))
      exact hv (hbij.injective (by rw [h0]; rfl))
    let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
    have hL : (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
        Canon.differential (𝓡 3) (𝓡 3) f p := rfl
    refine ⟨L, ?_, Canon.isPositiveFrame_differential_single h⟩
    rw [← hasMFDerivAt_iff_hasFDerivAt hf, hL]
    exact hmd.hasMFDerivAt
  · rintro ⟨L, hL, hpos⟩
    have hd : Canon.differential (𝓡 3) (𝓡 3) f p = L :=
      ((hasMFDerivAt_iff_hasFDerivAt hf _ _).2 hL).mfderiv
    rw [Canon.PreservesOrientationAt, hd]
    refine Canon.preservesOrientation_of_isPositiveFrame L.bijective
      (Canon.isPositiveFrame_orientation_self _) rfl ?_
    refine (congrArg (Canon.IsPositiveFrame (o.orient (f p))) (funext fun k => ?_)).mpr hpos
    simp [Canon.frameMap]

/-- **Positive tube maps.** A continuous map from `ℝ × ℂ` to an oriented 3-manifold is positive at
the point `x` of the axis in the sense of the proofs exactly when it preserves orientation there in
the official sense, with `ℝ × ℂ` read as space. -/
theorem isPositiveTubeAt_iff (o : Manifold.Orientation (𝓡 3) M) (Φ : C(ℝ × ℂ, M)) (x : ℝ) :
    Canon.IsPositiveTubeAt (Manifold.Orientation.otherEquiv o) Φ x ↔
      (Manifold.Orientation.euclidean 3).PreservesAt o (Φ ∘ Canon.PropertyR.lineTimesPlane)
        (Canon.PropertyR.lineTimesPlane.symm (x, 0)) := by
  rw [← preservesOrientationAt_otherEquiv_iff, Manifold.otherEquiv_euclidean,
    preservesOrientationAt_standard_iff _
      (Φ.continuous.comp Canon.PropertyR.lineTimesPlane.continuous)]
  simp only [comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  rfl

end Published2.Links.ManifoldOrientation
