/-
The components of forms in the coordinate of the covering.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveIndependence
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveStart

/-!
# Components in the coordinate of the covering

The function `x` is a complex coordinate of the covering of the curve of genus two at the ordinary
points.  A one-form with values in the imaginary quaternions is given by its components in a frame.
It is the real part of `F dx`, with three complex functions `F`.

## Main definitions

* `FurtherProofs.PropertyP.coordCoeff`: the functions `F`.
* `FurtherProofs.PropertyP.coordRe`, `FurtherProofs.PropertyP.coordIm`: their real and imaginary
  parts, as quaternions.
-/

open scoped Manifold Quaternion
open Manifold
open FloerAnalysis.Diag.Hyperelliptic

noncomputable section

namespace FurtherProofs.PropertyP

/-- The unit quaternions of the components. -/
def partUnit (l : Fin 3) : ℍ[ℝ] := (![unitI, unitJ, unitI * unitJ] : Fin 3 → ℍ[ℝ]) l

theorem partUnit_mul_self (l : Fin 3) : partUnit l * partUnit l = -1 := by
  fin_cases l
  · exact unitI_mul_self
  · exact unitJ_mul_self
  · calc unitI * unitJ * (unitI * unitJ) = unitI * (unitJ * unitI) * unitJ := by noncomm_ring
      _ = -(unitI * unitI) * (unitJ * unitJ) := by rw [unitJ_mul_unitI]; noncomm_ring
      _ = -1 := by rw [unitI_mul_self, unitJ_mul_self]; noncomm_ring

theorem norm_partUnit (l : Fin 3) : ‖partUnit l‖ = 1 := by
  have h1 : ‖partUnit l‖ ^ 2 = 1 := by rw [sq, ← norm_mul, partUnit_mul_self, norm_neg, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

/-- The complex structure of the covering. -/
theorem isQuarterTurn_liftFrame {n : Fin 3 → Curve 2 → ℝ}
    {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}
    (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r) (p : curveRoots.Cover) :
    IsQuarterTurn (fun i => n i (curveRoots.proj p)) fun i => curveRoots.liftFrame u i p := by
  intro i
  have h1 := ((isLocalDiffeomorph_curveRoots_proj.contMDiff p).mdifferentiableAt
    (by simp)).hasMFDerivAt
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℂ] ℂ, HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) curveRoots.proj p L := ⟨_, h1⟩
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) curveRoots.proj p (L.restrictScalars ℝ) :=
    ⟨hL.1, hL.2.restrictScalars ℝ⟩
  obtain ⟨X, hX⟩ : ∃ X : Fin 3 → ℂ, ∀ i, X i = curveRoots.liftFrame u i p := ⟨_, fun i => rfl⟩
  have h3 : ∀ i, L (X i) = u i (curveRoots.proj p) := fun i => by
    rw [hX]
    exact (congrArg (fun T : ℂ →L[ℝ] ℂ => T (curveRoots.liftFrame u i p)) h2.mfderiv).symm.trans
      (RootData.mfderiv_proj_liftFrame i p)
  have h4 : Function.Injective L := by
    have h5 := (RootData.isInvertible_mfderiv_proj (I := 𝓘(ℝ, ℂ)) p).injective
    rw [h2.mfderiv] at h5
    exact h5
  have h5 : ∀ (r : ℝ) (z : ℂ), L (r • z) = r • L z := fun r z =>
    (L.restrictScalars ℝ).map_smul r z
  have h6 : Complex.I * X i = n (i + 2) (curveRoots.proj p) • X (i + 1) -
      n (i + 1) (curveRoots.proj p) • X (i + 2) := h4 (by
    rw [← smul_eq_mul, map_smul, map_sub, h5, h5, h3, h3, h3]
    exact hu (curveRoots.proj p) i)
  rw [hX, hX, hX] at h6
  exact h6

variable (u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r) (A : Fin 3 → ℍ[ℝ])
  (p : curveRoots.Cover)

/-- The coefficient of `dx` in the component `l` of the form with the components `A k` in the
frame. -/
def coordCoeff (l : Fin 3) : ℂ :=
  complexCoeff (fun m => quaternionPart l (A m))
    fun m => frameDeriv (curveRoots.liftFrame u) m coverCoord p

/-- The real part of the coefficients: the component of the form in the direction `1`. -/
def coordRe : ℍ[ℝ] := ∑ l, (coordCoeff u A p l).re • partUnit l

/-- The imaginary part of the coefficients: minus the component of the form in the direction
`i`. -/
def coordIm : ℍ[ℝ] := ∑ l, (coordCoeff u A p l).im • partUnit l

end FurtherProofs.PropertyP
