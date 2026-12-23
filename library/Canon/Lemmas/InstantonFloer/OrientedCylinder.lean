/-
The cylinder over a closed manifold as an oriented cobordism, with orientations by chart signs.
-/
import Canon.Lemmas.Bordism.ToCobordism
import Canon.Lemmas.InstantonFloer.CylinderSign

/-!
# The oriented cylinder

For a closed manifold `M` of dimension `m` with an orientation `o` by chart signs
(`HQFT.ManifoldOrientation`), the cylinder `[0, 1] × M` with the orientation
`InstantonFloer.OrientedCylinder.orientation o` is an oriented cobordism from `(M, o)` to
`(M, o)`.

## Main definitions

* `InstantonFloer.orientedCylinder M o`: the cylinder over `M`, as an oriented cobordism from
  `(M, o)` to `(M, o)`.

## Main results

* `InstantonFloer.isCylinder_orientedCylinder`: it is the cylinder on `(M, o)`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Manifold.ProdOverHalfSpace

noncomputable section

namespace InstantonFloer

open OrientedCylinder

variable {m : ℕ} (M : BordismB.ClosedOrientedManifold m)

/-- The incoming end of the cylinder over `M` is its slice at the level `0`. -/
theorem cylinder_incl_inl (y : M.carrier) :
    (BordismB.cylinder M).toCobordism.incl (Sum.inl y) =
      (ofProd (⊥, y) : OrientedCylinder.Space m M.carrier) :=
  inEnd_cylinder M y

/-- The outgoing end of the cylinder over `M` is its slice at the level `1`. -/
theorem cylinder_incl_inr (y : M.carrier) :
    (BordismB.cylinder M).toCobordism.incl (Sum.inr y) =
      (ofProd (⊤, y) : OrientedCylinder.Space m M.carrier) :=
  outEnd_cylinder M y

/-- The differential of the incoming end of the cylinder over `M` is
`v ↦ (0, v 0, …, v (m - 1))`. -/
theorem mfderiv_cylinder_incl_inl (y : M.carrier) :
    mfderiv (𝓡 m) (𝓡∂ (m + 1)) (BordismB.cylinder M).toCobordism.incl (Sum.inl y) =
      (modelEquiv m).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin m))) :=
  mfderiv_ends_inl M y

/-- The differential of the outgoing end of the cylinder over `M` is
`v ↦ (0, v 0, …, v (m - 1))`. -/
theorem mfderiv_cylinder_incl_inr (y : M.carrier) :
    mfderiv (𝓡 m) (𝓡∂ (m + 1)) (BordismB.cylinder M).toCobordism.incl (Sum.inr y) =
      (modelEquiv m).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin m))) :=
  mfderiv_ends_inr M y

/-- The cylinder over the closed manifold `M`, as an oriented cobordism from `(M, o)` to
`(M, o)` for an orientation `o` of `M` by chart signs: the cobordism underlying the cylinder
bordism, with the orientation `OrientedCylinder.orientation o`. -/
def orientedCylinder (o : HQFT.ManifoldOrientation (𝓡 m) M.carrier) : OrientedCobordism m o o :=
  { (BordismB.cylinder M).toCobordism with
    orientation := OrientedCylinder.orientation o
    isOriented := ⟨sign_mul_boundaryOrientationDet_inl_neg M o,
      sign_mul_boundaryOrientationDet_inr_pos M o⟩ }

/-- The identity map of a manifold preserves every orientation. -/
theorem OrientedCylinder.isPreserving_id {n : ℕ} {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [IsManifold (𝓡∂ (n + 1)) ∞ W]
    (o : HQFT.ManifoldOrientation (𝓡∂ (n + 1)) W) : o.IsPreserving o id := by
  intro p
  rw [mfderiv_id]
  change 0 < (((o.sign p * o.sign p : ℤˣ) : ℤ) : ℝ) *
    LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
  rw [Int.units_mul_self, LinearMap.det_id]
  simp

/-- The oriented cylinder over `(M, o)` is the cylinder on `(M, o)`, by the exchange
`(t, y) ↦ (y, t)` of the factors. -/
theorem isCylinder_orientedCylinder (o : HQFT.ManifoldOrientation (𝓡 m) M.carrier) :
    Cobordism.IsCylinder (orientedCylinder M o) (BordismB.cylinderDiffeomorphSwap M) :=
  ⟨OrientedCylinder.isPreserving_id (OrientedCylinder.orientation o), fun y =>
    ⟨BordismB.cylinderDiffeomorphSwap_inEnd M y, BordismB.cylinderDiffeomorphSwap_outEnd M y⟩⟩

end InstantonFloer
