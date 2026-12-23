import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Skein.Module

/-!
# Reversing the orientation exchanges the two smoothings

The reflection `(x, y, z) ↦ (-x, y, z)` of `ℝ³` maps the standard crossing onto itself, exchanges
its two smoothings and reverses the orientation.  Hence a skein triple `(L₊, L₀, L∞)` of an
oriented manifold is a skein triple `(L₊, L∞, L₀)` of the manifold with the reversed orientation,
and the skein module of the reversed manifold at `A` is the skein module of the manifold at
`A⁻¹`, by the identity on framed links.

## Main definitions and results

* `FurtherProofs.DInvariant.Skein.crossingMirror`: the reflection `(x, y, z) ↦ (-x, y, z)` of
  `ℝ³`.
* `FurtherProofs.DInvariant.Skein.reverses_crossingMirror`: it reverses the standard orientation.
* `FurtherProofs.DInvariant.Skein.IsOrientedBall.comp_crossingMirror`: an oriented coordinate ball
  of the reversed manifold, composed with the reflection, is an oriented coordinate ball of the
  manifold. -/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Skein

open _root_.Skein

/-- The matrix of the reflection of `ℝ³` in the plane `x = 0`. -/
def crossingMirrorMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1, 0, 0; 0, 1, 0; 0, 0, 1]

/-- The reflection has determinant `-1`. -/
theorem det_crossingMirrorMatrix : crossingMirrorMatrix.det = -1 := by
  simp [crossingMirrorMatrix, Matrix.det_fin_three]

/-- The reflection of `ℝ³` in the plane `x = 0`, as a linear map: it sends `(x, y, z)` to
`(-x, y, z)`. -/
def crossingMirrorLin : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toLpLin 2 2 crossingMirrorMatrix

/-- The reflection has determinant `-1` as a linear map. -/
theorem det_crossingMirrorLin : LinearMap.det crossingMirrorLin = -1 := by
  unfold crossingMirrorLin
  rw [Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, det_crossingMirrorMatrix]

/-- The reflection sends `(x, y, z)` to `(-x, y, z)`. -/
theorem crossingMirrorLin_apply (p : EuclideanSpace ℝ (Fin 3)) :
    crossingMirrorLin p = !₂[-p 0, p 1, p 2] := by
  ext k
  fin_cases k <;>
    simp [crossingMirrorLin, crossingMirrorMatrix, Matrix.toLpLin_apply, dotProduct,
      Fin.sum_univ_three]

/-- The reflection of `ℝ³` in the plane `x = 0`, `(x, y, z) ↦ (-x, y, z)`, as a continuous
linear equivalence. -/
def crossingMirror : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearMap.equivOfDetNeZero crossingMirrorLin
    (by rw [det_crossingMirrorLin]; norm_num)).toContinuousLinearEquiv

/-- The reflection sends `(x, y, z)` to `(-x, y, z)`. -/
theorem crossingMirror_apply (p : EuclideanSpace ℝ (Fin 3)) :
    crossingMirror p = !₂[-p 0, p 1, p 2] :=
  crossingMirrorLin_apply p

/-- The reflection reverses the standard orientation of `ℝ³`. -/
theorem reverses_crossingMirror :
    (Manifold.Orientation.euclidean 3).Reverses (Manifold.Orientation.euclidean 3)
      crossingMirror := by
  have h := Manifold.Orientation.preserves_ofModel_continuousLinearEquiv crossingMirror
    (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation)
  have hmap : Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))
      crossingMirror.toLinearEquiv
      (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
      -Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := by
    rw [Orientation.map_eq_neg_iff_det_neg _ _ (by simp)]
    have : (crossingMirror.toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = crossingMirrorLin := by
      ext p : 1
      rfl
    rw [this, det_crossingMirrorLin]
    norm_num
  rw [hmap] at h
  exact h

/-- The reflection maps the standard cube into itself. -/
theorem crossingMirror_mem_standardBall {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    crossingMirror p ∈ standardBall := by
  intro k
  rw [crossingMirror_apply]
  fin_cases k
  · simpa using hp 0
  · simpa using hp 1
  · simpa using hp 2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- An oriented coordinate ball of the manifold with the reversed orientation, composed with the
reflection of `ℝ³`, is an oriented coordinate ball of the manifold. -/
theorem IsOrientedBall.comp_crossingMirror {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall (-o) φ) :
    IsOrientedBall o (φ ∘ crossingMirror) := by
  obtain ⟨h1, h2, h3⟩ := hφ
  have h2' : (-Manifold.Orientation.euclidean 3).Preserves o φ := by
    rw [← Manifold.Orientation.preserves_neg_neg_iff, Manifold.Orientation.neg_neg]
    exact h2
  refine ⟨h1.comp crossingMirror.contDiff.contMDiff, fun x => ?_, ?_⟩
  · have hd1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ (crossingMirror x) :=
      h1.mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        crossingMirror x :=
      (crossingMirror.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
    exact (h2' (crossingMirror x)).comp (reverses_crossingMirror x) hd1 hd2
  · intro p hp q hq hpq
    exact crossingMirror.injective
      (h3 (crossingMirror_mem_standardBall hp) (crossingMirror_mem_standardBall hq) hpq)

end FurtherProofs.DInvariant.Skein
