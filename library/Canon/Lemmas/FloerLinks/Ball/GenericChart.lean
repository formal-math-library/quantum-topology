/-
Charts of the boundary of a linked ball in which the link has a regular projection.
-/
import Canon.Diagram.Projection
import Canon.Lemmas.Diagram.BirthDiagram
import Canon.Lemmas.FloerLinks.Ball.ChartStandard

/-!
# Charts in general position

Off every boundary point that misses the link there are charts of the boundary of a linked ball in
which the link has a regular vertical projection: a linear automorphism of `ℝ³` of positive
determinant, after any chart, puts the link into general position.

## Main results

* `FloerLinks.Ball.exists_linkChart_point`: charts off a given point.
* `FloerLinks.Ball.exists_linkChart_isProjectionOf`: charts in which the link is in general
  position.
-/

open scoped Manifold ContDiff
open Module Set Function FoamCat

noncomputable section

namespace FloerLinks.Ball

variable {X : BallLink}

/-- Off every boundary point that misses the link there is a chart. -/
theorem exists_linkChart_point {p : X.space} (hp : p ∈ (𝓡∂ 4).boundary X.space)
    (hoff : p ∉ X.link.carrier) : ∃ c : LinkChart X, c.point = p := by
  obtain ⟨φ, h⟩ := X.exists_parametrization'
  obtain ⟨v, rfl⟩ := exists_sphere_eq h hp
  have hv : φ (poleRot v (EuclideanSpace.single 3 1)) = φ v := by rw [poleRot_pole]
  obtain ⟨c, hc, -⟩ := exists_linkChart X _ _ (isChart_rotatedChart h (det_poleRot v) (hv ▸ hoff))
  exact ⟨c, hc.trans hv⟩

/-- **Charts in general position.**  Off every boundary point that misses the link there is a chart
in which the link has a regular vertical projection. -/
theorem exists_linkChart_isProjectionOf {p : X.space} (hp : p ∈ (𝓡∂ 4).boundary X.space)
    (hoff : p ∉ X.link.carrier) :
    ∃ (c : LinkChart X) (P : Diagram.PlaneDiagram X.numComponents),
      c.point = p ∧ P.IsProjectionOf c.link := by
  obtain ⟨c, rfl⟩ := exists_linkChart_point hp hoff
  obtain ⟨v, hv, hv1, hv2, hv3⟩ := (Knot.RegularProjection.dense_regular_directions fun i =>
    (c.link.contDiff i).of_le (WithTop.coe_le_coe.2 le_top)).inter_open_nonempty
      {v : EuclideanSpace ℝ (Fin 3) | v 2 ≠ 0}
      (isOpen_ne_fun (EuclideanSpace.proj 2).continuous continuous_const)
      ⟨EuclideanSpace.single 2 1, by simp⟩
  let A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)
  have hA : Injective A := fun a b e => Prod.ext
    (by simpa [A] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) e)
    (by simpa [A] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) e)
  obtain ⟨Φ, -, hdet, -, -, hΦ⟩ := Knot.Link.exists_linearPosition A hA (v := v) (by
    rintro ⟨u, rfl⟩
    exact hv (by simp [A]))
  obtain ⟨h1, h2, h3⟩ := c.link.generalPosition_mapEquiv Φ hΦ hv1 hv2 hv3
  have hg : IsPositiveDiffeo Φ.symm := ⟨Φ.symm.contDiff, Φ.symm.bijective, fun x => by
    rw [Φ.symm.fderiv]
    have h : LinearMap.det (Φ.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) *
        LinearMap.det (Φ.symm.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) = 1 :=
      LinearEquiv.det_mul_det_symm Φ.toLinearEquiv
    exact pos_of_mul_pos_right (h ▸ one_pos) hdet.le⟩
  have hc := c.isChart'.comp_diffeo hg
  exact ⟨⟨c.point, _, hc, c.link.mapEquiv Φ, ⟨_, hc⟩, fun i t => by
    rw [comp_apply, Knot.Link.mapEquiv_apply, Φ.symm_apply_apply]
    exact c.isLinkInChart'.2 i t⟩, _, rfl,
    Diagram.PlaneDiagram.isProjectionOf_ofLink _ h1 h2 h3⟩

end FloerLinks.Ball

end
