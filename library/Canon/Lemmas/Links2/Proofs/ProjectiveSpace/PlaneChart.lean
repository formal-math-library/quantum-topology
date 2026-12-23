import Canon.Lemmas.Skein.ProjectiveSpace.PlaneFibred
import Canon.Published3.LinearAlgebra.AffineChart

/-!
# The affine charts of the projective plane

The proofs on the skeins of the projective three-space use the three affine charts of the projective
plane, which are those of real projective space as a manifold.  They are the official affine charts.

## Main definition and results

* `Published2.Links.ProjectivePlane.homogeneous n`: the points of real projective space as a manifold
  and those with real homogeneous coordinates.
* `Published2.Links.ProjectivePlane.affineChart_eq`: the affine charts of real projective space.
* `Published2.Links.ProjectivePlane.planeChart_eq`: those of the proofs.
-/

open Function
open scoped LinearAlgebra.Projectivization

namespace Published2.Links.ProjectivePlane

/-- The points of the manifold `ℝPⁿ` are the points with `n + 1` real homogeneous coordinates. -/
noncomputable def homogeneous (n : ℕ) : FinRealProjectiveSpace n ≃ ℙ ℝ (Fin (n + 1) → ℝ) where
  toFun := Projectivization.map (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toLinearMap
    (WithLp.linearEquiv 2 ℝ _).injective
  invFun := Projectivization.map (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.toLinearMap
    (WithLp.linearEquiv 2 ℝ _).symm.injective
  left_inv p := by
    induction p using Projectivization.ind with | h v hv => rfl
  right_inv p := by
    induction p using Projectivization.ind with | h v hv => rfl

/-- **The affine charts of real projective space** as a manifold are the official ones, in every
point, outside the domain of the chart too. -/
theorem affineChart_eq {n : ℕ} (j : Fin (n + 1)) :
    (FinRealProjectiveSpace.affineChart j).toPartialEquiv =
      ((homogeneous n).transPartialEquiv (Published3.affineChart j).toPartialEquiv).transEquiv
        (WithLp.equiv 2 (Fin n → ℝ)).symm := by
  have h (p : FinRealProjectiveSpace n) : ∃ v : EuclideanSpace ℝ (Fin (n + 1)), ∃ hv : v ≠ 0,
      ∃ a : ℝˣ, p = Projectivization.mk ℝ v hv ∧ (homogeneous n p).rep = a • v.ofLp := by
    induction p using Projectivization.ind with | h v hv =>
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v.ofLp
      ((WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).map_ne_zero_iff.2 hv)
    exact ⟨v, hv, a, rfl, ha.symm⟩
  refine PartialEquiv.ext (fun p => ?_) (fun y => rfl) (Set.ext fun p => ?_)
  · obtain ⟨v, hv, a, rfl, ha⟩ := h p
    refine congrArg (WithLp.toLp 2) (funext fun k => ?_)
    change v (j.succAbove k) / v j = ((homogeneous n _).rep j)⁻¹ * (homogeneous n _).rep _
    simp [ha, Units.smul_def, div_eq_inv_mul, mul_assoc]
  · obtain ⟨v, hv, a, rfl, ha⟩ := h p
    change v j ≠ 0 ↔ (homogeneous n _).rep j ≠ 0
    simp [ha, Units.smul_def]

/-- **The affine charts of the projective plane** that the proofs use are the official ones. -/
theorem planeChart_eq (j : Fin 3) :
    (Skein.RP3.planeChart j).toPartialEquiv =
      ((homogeneous 2).transPartialEquiv (Published3.affineChart j).toPartialEquiv).transEquiv
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm :=
  affineChart_eq j

end Published2.Links.ProjectivePlane
