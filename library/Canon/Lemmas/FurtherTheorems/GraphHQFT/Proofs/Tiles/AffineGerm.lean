/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.SelfIntersectionSign
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Affine changes of the parameters of a germ

An affine map of the plane followed by a local diffeomorphism to an oriented surface is one, and
the determinant tells whether it has the same orientation.

## Main results

* `FurtherTheorems.GraphHQFT.preservesAt_comp_affine`: the sign rule.
-/

open Function Filter Topology Module
open Manifold.WhitneyPlane (oPlane planeOrientation)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The complex plane with its coordinates. -/
def complexCoords : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- The coordinates of the plane. -/
def planeCoords : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  complexCoords.toContinuousLinearEquiv.trans Complex.equivRealProdCLM

theorem isLocalDiffeomorphAt_planeCoords :
    IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ planeCoords 0 :=
  planeCoords.toDiffeomorph.isLocalDiffeomorph 0

theorem exists_preservesAt_planeCoords :
    ∃ a, (Manifold.Orientation.ofModel (𝓡 2) a).PreservesAt oPlane planeCoords 0 := by
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.ofModel (𝓡 2)
    (finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation) oPlane
    (isLocalDiffeomorphAt_planeCoords.mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
  · exact ⟨_, h⟩
  · exact ⟨-_, by
      rw [← Manifold.Orientation.neg_ofModel]
      exact Manifold.Orientation.preservesAt_neg_left_iff.2 h⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S}

/-- **The sign rule** for affine changes of the parameters. -/
theorem preservesAt_comp_affine
    {a : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    (ha : (Manifold.Orientation.ofModel (𝓡 2) a).PreservesAt oPlane planeCoords 0)
    {g : ℝ × ℝ → S} {p : ℝ × ℝ} (hg : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g p) {s b : Bool}
    (hs : oPlane.PreservesAt (if s then o else -o) g p) {A : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hA : if b then 0 < A.det else A.det < 0) {m : EuclideanSpace ℝ (Fin 2) → S}
    (hm : ∀ᶠ v in 𝓝 0, g (p + A (planeCoords v)) = m v) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ m 0 ∧
      (Manifold.Orientation.ofModel (𝓡 2) a).PreservesAt (if s == b then o else -o) m 0 := by
  have hdet : A.det ≠ 0 := by
    cases b
    exacts [hA.ne, (show 0 < A.det from hA).ne']
  let φ : ℝ × ℝ → ℝ × ℝ := fun q => p + A q
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.add A.contDiff
  have hd : ∀ q, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) φ q = A := fun q => by
    rw [mfderiv_eq_fderiv]
    exact (A.hasFDerivAt.const_add p).fderiv
  have hφl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ φ (planeCoords 0) :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun q => hφ.contMDiff q) (by
        rw [hd]
        exact (ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero A hdet).bijective)
  have hφo : oPlane.PreservesAt (if b then oPlane else -oPlane) φ (planeCoords 0) := by
    cases b
    · exact Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl (hd _) hA
    · exact Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl (hd _) hA
  have hp : φ (planeCoords 0) = p := by simp [φ]
  have hgo : (if b then oPlane else -oPlane).PreservesAt (if s == b then o else -o) g
      (φ (planeCoords 0)) := by
    rw [hp]
    cases b
    · have := hs.neg
      cases s <;> simpa [Manifold.Orientation.neg_neg] using this
    · cases s <;> simpa using hs
  have h₁ := hφl.comp (𝓡 2) S (hp.symm ▸ hg)
  refine ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (isLocalDiffeomorphAt_planeCoords.comp (𝓡 2) S h₁) hm,
    Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ hm⟩
  exact (hgo.comp hφo (by rw [hp]; exact hg.mdifferentiableAt (by simp))
    (hφl.mdifferentiableAt (by simp))).comp ha (h₁.mdifferentiableAt (by simp))
    (isLocalDiffeomorphAt_planeCoords.mdifferentiableAt (by simp))

end FurtherTheorems.GraphHQFT

end
