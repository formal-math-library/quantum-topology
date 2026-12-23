/-
Height changes of a thickened surface that depend on the point of the surface.
-/
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Skein.Algebra
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Height changes

A map `(x, t) ↦ (x, k (x, t))` of a thickened surface preserves its orientation where `k` increases
along the line.

## Main results

* `FurtherNotions.ColouredCylinder.preservesAt_heightChange`
-/

open scoped Manifold ContDiff
open Manifold Skein

noncomputable section

namespace FurtherNotions.ColouredCylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **A height change preserves orientation** where it increases along the line. -/
theorem preservesAt_heightChange (o : Manifold.Orientation I S) {k : S × ℝ → ℝ} {p : S × ℝ}
    (hk : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) k p) {b : ℝ}
    (hb : HasDerivAt (fun t => k (p.1, t)) b p.2) (h0 : 0 < b) :
    (thickenedOrientation o).PreservesAt (thickenedOrientation o) (fun q => (q.1, k q)) p := by
  let D : E × ℝ →L[ℝ] ℝ := mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) k p
  have hD : D (0, 1) = b := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (p.1, t)) p.2
        ((0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ ℝ)) :=
      (hasMFDerivAt_const p.1 p.2).prodMk (hasMFDerivAt_id p.2)
    have h2 : HasFDerivAt (fun t => k (p.1, t))
        (D.comp ((0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ ℝ))) p.2 :=
      hasMFDerivAt_iff_hasFDerivAt.1
        (HasMFDerivAt.comp p.2 (hk.hasMFDerivAt : HasMFDerivAt _ _ k (p.1, p.2) D) h1)
    rw [← h2.hasDerivAt.unique hb]
    simp
  have hder : HasMFDerivAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (fun q : S × ℝ => (q.1, k q)) p
      ((ContinuousLinearMap.fst ℝ E ℝ).prod D) :=
    (hasMFDerivAt_fst (I := I) (I' := 𝓘(ℝ, ℝ)) p).prodMk hk.hasMFDerivAt
  refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos
    (o := thickenedOrientation o) rfl rfl hder.mfderiv ?_
  have hdec : (((ContinuousLinearMap.fst ℝ E ℝ).prod D : E × ℝ →L[ℝ] E × ℝ) :
      E × ℝ →ₗ[ℝ] E × ℝ) =
      LinearMap.transvection ((D : E × ℝ →ₗ[ℝ] ℝ) ∘ₗ LinearMap.inl ℝ E ℝ ∘ₗ LinearMap.fst ℝ E ℝ)
        (0, 1) ∘ₗ LinearMap.prodMap LinearMap.id (b • LinearMap.id) := by
    refine LinearMap.ext fun q => ?_
    have h1 : D q = D (q.1, 0) + q.2 * b := by
      rw [← hD, ← smul_eq_mul, ← map_smul, ← map_add]
      simp
    refine Prod.ext ?_ ?_
    · simp [LinearMap.transvection]
    · simp [LinearMap.transvection, h1, mul_comm, add_comm]
  rw [hdec, LinearMap.det_comp, LinearMap.transvection.det, LinearMap.det_prodMap,
    LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id]
  have h1 : D (0, 0) = 0 := map_zero D
  simpa [h1] using h0

end FurtherNotions.ColouredCylinder
