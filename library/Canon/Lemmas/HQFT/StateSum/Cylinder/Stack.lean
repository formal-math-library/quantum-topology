/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.OrientationPreserving
import Canon.Lemmas.HQFT.StateSum.Cylinder.Construct

/-!
# Cylinders over X-homeomorphisms

An X-homeomorphism times the identity of the segment is an X-homeomorphism of cylinders.

## Main definitions

* `HQFT.XManifold.cylinderMap f`: for `f : M → N` the X-homeomorphism `id × f` from the cylinder
  over `M` to the cylinder over `N`.
-/

open scoped Manifold ContDiff
open Set Manifold Manifold.ProdOverHalfSpace InstantonFloer

universe u v

noncomputable section

namespace HQFT.XManifold

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

section Map

variable {M N : XManifold.{u} X x n} (f : M.XHomeomorph N)

/-- The identity of the segment times `f`, as a diffeomorphism of cylinders. -/
def cylinderDiffeomorph : OrientedCylinder.Space n M.M ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯
    OrientedCylinder.Space n N.M :=
  ((ProdOverHalfSpace.diffeomorph n (Icc (0 : ℝ) 1 × M.M) ∞).symm.trans
    ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr f.toDiffeomorph)).trans
    (ProdOverHalfSpace.diffeomorph n (Icc (0 : ℝ) 1 × N.M) ∞)

/-- The determinant of the differential of `id × f` in the preferred charts is that of `f`. -/
theorem det_mfderiv_cylinderDiffeomorph (p : OrientedCylinder.Space n M.M) :
    LinearMap.det (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (cylinderDiffeomorph f) p).toLinearMap =
      LinearMap.det (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
        mfderiv (𝓡 n) (𝓡 n) f.toDiffeomorph (toProd p).2).toLinearMap := by
  have hf : MDifferentiableAt (𝓡 n) (𝓡 n) f.toDiffeomorph (toProd p).2 :=
    f.toDiffeomorph.mdifferentiable (by simp) _
  have hi : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)
      (toProd p).1 := mdifferentiableAt_id
  have h1 := (hi.prodMap hf).hasMFDerivAt
  rw [mfderiv_prodMap hi hf, mfderiv_id] at h1
  have h2 := ((hasMFDerivAt_ofProd (m := n)
    (Prod.map id f.toDiffeomorph (toProd p))).comp (toProd p) h1).comp p (hasMFDerivAt_toProd p)
  rw [show (cylinderDiffeomorph f : OrientedCylinder.Space n M.M → OrientedCylinder.Space n N.M) =
    (ofProd ∘ Prod.map id f.toDiffeomorph) ∘ toProd from rfl, h2.mfderiv]
  change LinearMap.det ((modelEquiv n).toLinearEquiv.toLinearMap ∘ₗ
    ((LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _).prodMap
      (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
        mfderiv (𝓡 n) (𝓡 n) f.toDiffeomorph (toProd p).2).toLinearMap) ∘ₗ
    (modelEquiv n).toLinearEquiv.symm.toLinearMap) = _
  rw [LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul]

/-- For an X-homeomorphism `f : M → N`, the X-homeomorphism `id × f` from the cylinder over `M`
to the cylinder over `N`, which is `f` on both bases. -/
def cylinderMap : M.cylinderCobordism.XHomeomorph N.cylinderCobordism where
  toDiffeomorph := cylinderDiffeomorph f
  isPreserving := fun (p : OrientedCylinder.Space n M.M) => by
    have hs : M.cylinderCobordism.orientation.sign p *
        N.cylinderCobordism.orientation.sign (cylinderDiffeomorph f p) =
        M.orientation.sign (toProd p).2 * N.orientation.sign (f.toDiffeomorph (toProd p).2) := by
      by_cases hp : ((toProd p).1 : ℝ) < 1
      · exact congrArg₂ (· * ·) (OrientedCylinder.sign_of_lt _ hp)
          (OrientedCylinder.sign_of_lt _ hp)
      · exact (congrArg₂ (· * ·) (OrientedCylinder.sign_of_not_lt M.orientation (p := p) hp)
          (OrientedCylinder.sign_of_not_lt N.orientation (p := cylinderDiffeomorph f p) hp)).trans
          (neg_mul_neg _ _)
    exact (f.isPreserving (toProd p).2).trans_eq (congrArg₂ (· * ·)
      (congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) hs.symm)
      (det_mfderiv_cylinderDiffeomorph f p).symm)
  base₀ := f
  base₁ := f
  incl₀_comp _ := rfl
  incl₁_comp _ := rfl
  charMap_comp := fun (w : OrientedCylinder.Space n M.M) => f.charMap_comp (toProd w).2

end Map

end HQFT.XManifold

end
