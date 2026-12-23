/-
A criterion for charts of space over open sets of the plane.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.ColumnChart
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.SpanChart

/-!
# A criterion for charts of space over open sets of the plane

## Main result

* `FurtherProofs.SingularCube.isColumnChart_of_hasDerivAt`: a smooth map that lifts the lines
  parallel to the first axis evenly is a chart if its shadow is one.
-/

open Diagram
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

/-- A smooth map that carries the lines parallel to the first axis evenly upwards is a chart of
space if its shadow is a chart of the plane. -/
theorem isColumnChart_of_hasDerivAt {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hψ : ContDiff ℝ ∞ ψ) {a : ℝ} (ha : 0 < a)
    (hs : ∀ q (h : ℝ), ψ (q + h • EuclideanSpace.single 0 1) =
      ψ q + (a * h) • EuclideanSpace.single 2 1)
    (hd : ∀ q, ∃ u v,
      HasDerivAt (fun t : ℝ => vertProj (ψ (q + t • EuclideanSpace.single 1 1))) u 0 ∧
      HasDerivAt (fun t : ℝ => vertProj (ψ (q + t • EuclideanSpace.single 2 1))) v 0 ∧
        0 < planeDet u v)
    (hi : ∀ p q, vertProj (ψ p) = vertProj (ψ q) → p 1 = q 1 ∧ p 2 = q 2) : IsColumnChart ψ := by
  have hinj : Function.Injective ψ := by
    intro p q hpq
    obtain ⟨h1, h2⟩ := hi p q (congrArg vertProj hpq)
    have h3 : p = q + (p 0 - q 0) • EuclideanSpace.single 0 1 := by
      ext k
      fin_cases k <;> simp [h1, h2]
    rw [h3, hs, add_eq_left, smul_eq_zero_iff_left (by simp), mul_eq_zero_iff_left ha.ne'] at hpq
    rw [h3, hpq, zero_smul, add_zero]
  refine ⟨⟨hψ.contMDiff, fun q => ?_, hinj.injOn⟩, hinj, a, ha, hs⟩
  have hl (v : EuclideanSpace ℝ (Fin 3)) :
      HasDerivAt (fun t : ℝ => ψ (q + t • v)) (fderiv ℝ ψ q v) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 (hψ.differentiable (by simp) q).hasFDerivAt
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q) (by simp)
  have h0 : fderiv ℝ ψ q (EuclideanSpace.single 0 1) = a • EuclideanSpace.single 2 1 := by
    refine (hl _).unique ?_
    simp only [hs]
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul a).smul_const
      (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))).const_add (ψ q)
  have hv (v u) (h : HasDerivAt (fun t : ℝ => vertProj (ψ (q + t • v))) u 0) :
      vertProj (fderiv ℝ ψ q v) = u :=
    (vertProjL.hasFDerivAt.comp_hasDerivAt 0 (hl v)).unique h
  obtain ⟨u, v, hu, hv', hpos⟩ := hd q
  rw [← hv _ _ hu, ← hv _ _ hv'] at hpos
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  refine (mul_pos ha hpos).trans_eq ?_
  simp [planeDet, vertProj, h0]
  ring

end FurtherProofs.SingularCube
