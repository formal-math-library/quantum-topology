/-
The orientation given by the standard tube around the great circle.
-/
import Canon.Lemmas.Knot.UnknotLiftSurgery
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# The orientation of the standard tube around the great circle

The coordinates of the core and of the disc of the standard tube give the sphere its standard
orientation, as the boundary of the ball.

## Main results

* `Knot.UnknotSurgery.preserves_tubeCoord`.
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace Knot.UnknotSurgery

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Core and disc of the standard tube give the standard orientation of the sphere. -/
theorem preserves_tubeCoord :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) tubeCoord := by
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) := fun y => (tubeCoord y).1
  have hF : DifferentiableAt ℝ F 0 :=
    ((contMDiff_coe_sphere.comp contMDiff_tubeCoord).contDiff.differentiable (by simp)) 0
  have hcol : ∀ j : Fin 3, fderiv ℝ F 0 (EuclideanSpace.single j 1) =
      EuclideanSpace.single j.succ 1 := by
    intro j
    have hline : HasDerivAt (fun t : ℝ => t • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))
    have hchain : HasDerivAt (fun t : ℝ => F (t • EuclideanSpace.single j 1))
        (fderiv ℝ F 0 (EuclideanSpace.single j 1)) 0 :=
      hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (zero_smul ℝ _).symm
    have hs : HasDerivAt (fun t : ℝ => (Real.sqrt (1 + t ^ 2))⁻¹) 0 0 := by
      have h := (((hasDerivAt_pow 2 (0 : ℝ)).const_add 1).sqrt (by norm_num)).fun_inv (by norm_num)
      simpa using h
    ext i
    have hc : HasDerivAt (fun t : ℝ => F (t • EuclideanSpace.single j 1) i)
        (fderiv ℝ F 0 (EuclideanSpace.single j 1) i) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hchain
    refine hc.unique ?_
    simp only [F, tubeCoord_eq, SphereTube.coe_tubeMap, SphereTube.tubeFun, SphereTube.rho,
      SphereTube.twist]
    fin_cases j <;> fin_cases i <;>
      simp [← sq]
    all_goals first
      | exact hasDerivAt_const _ _
      | simpa using Real.hasDerivAt_sin 0
      | simpa using Real.hasDerivAt_cos 0
      | simpa using hs
      | simpa [Pi.mul_def] using hs.mul (hasDerivAt_id (0 : ℝ))
  have h0 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3)
      tubeCoord 0 := by
    rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 3
      (contMDiff_tubeCoord.mdifferentiable (by simp) 0)]
    have hbase : F 0 = EuclideanSpace.single 0 1 := by
      ext i
      simp only [F, tubeCoord_eq, SphereTube.coe_tubeMap, SphereTube.tubeFun, SphereTube.rho,
        SphereTube.twist]
      fin_cases i <;> simp
    have hfam : (Fin.cons (F 0) fun j => fderiv ℝ F 0 (EuclideanSpace.single j 1)) =
        ⇑(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [hbase, hcol]
    change 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (Fin.cons (F 0) fun j => fderiv ℝ F 0 (EuclideanSpace.single j 1))
    rw [hfam, Module.Basis.det_self]
    norm_num
  exact fun y => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
    isOpen_univ isPreconnected_univ (contMDiff_tubeCoord.of_le (by simp)).contMDiffOn
    (fun z _ => mfderiv_tubeCoord_bijective z) (mem_univ (0 : EuclideanSpace ℝ (Fin 3))) h0
    (mem_univ y)

end Knot.UnknotSurgery
