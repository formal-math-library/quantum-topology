import Canon.Export.Manifold.PseudoGradient
import Canon.Lemmas.Manifold.MorseInvariance
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Mirror
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.SphereCritical
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Morse functions on the unit sphere

`Canon.BridgeSphere.IsSphereMorse g` says that a function `g` on space has only non-degenerate
critical points on the unit sphere, read in the two stereographic charts from the poles of the third
axis.  `Export.Manifold.IsMorseFunction` is the notion for any manifold.

## Main result

* `isSphereMorse_iff`: for a smooth function on space the two conditions on its restriction to the
  unit sphere are equivalent.
-/

open Canon.BridgeSphere Manifold Metric Module
open scoped Manifold ContDiff

namespace Published3.Links.SphereMorse

/-- A stereographic chart, as a map into the unit sphere, after a linear isomorphism `L`. -/
noncomputable def toSphere (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ) (s : Bool)
    (z : EuclideanSpace ℝ (Fin 2)) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨sphereChart s (L z), mem_sphere_zero_iff_norm.2 (norm_sphereChart s (L z))⟩

/-- A stereographic chart is a local diffeomorphism into the unit sphere. -/
theorem isLocalDiffeomorphAt_toSphere (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ) (s : Bool)
    (z : EuclideanSpace ℝ (Fin 2)) : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (toSphere L s) z :=
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  ⟨{ toFun := toSphere L s
     invFun := fun x => L.symm (sphereChartInv s x)
     source := Set.univ
     target := {x | 1 + (if s then -1 else 1) * (x : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0}
     map_source' := fun z _ => by
      show 1 + (if s then -1 else 1) * sphereChart s (L z) 2 ≠ 0
      rw [sphereChart_den]
      positivity
     map_target' := fun _ _ => Set.mem_univ _
     left_inv' := fun z _ => by
      show L.symm (sphereChartInv s (sphereChart s (L z))) = z
      rw [sphereChartInv_sphereChart, L.symm_apply_apply]
     right_inv' := fun x hx => Subtype.ext <| by
      show sphereChart s (L (L.symm (sphereChartInv s x))) = x
      rw [L.apply_symm_apply, sphereChart_sphereChartInv s (mem_sphere_zero_iff_norm.1 x.2) hx]
     open_source := isOpen_univ
     open_target := isOpen_ne_fun (by fun_prop) continuous_const
     contMDiffOn_toFun := (ContMDiff.codRestrict_sphere
      ((contDiff_sphereChart s).comp L.contDiff).contMDiff _).contMDiffOn
     contMDiffOn_invFun := fun x hx => ((L.symm.contDiff.contDiffAt.comp _
      (contDiffAt_sphereChartInv s hx)).contMDiffAt.comp x
        contMDiff_coe_sphere.contMDiffAt).contMDiffWithinAt }, Set.mem_univ _, fun _ _ => rfl⟩

/-- **Morse functions on the sphere agree**: for a smooth function `g` on space,
`Canon.BridgeSphere.IsSphereMorse g` holds exactly when the restriction of `g` to the unit sphere is
a Morse function. -/
theorem isSphereMorse_iff {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : ContDiff ℝ ∞ g) :
    IsSphereMorse g ↔ Export.Manifold.IsMorseFunction 2
      fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => g x := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hsm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => g x :=
    hg.contMDiff.comp contMDiff_coe_sphere
  have L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hgs (s : Bool) : ContDiff ℝ ∞ (g ∘ sphereChart s) := hg.comp (contDiff_sphereChart s)
  have hcomp (s : Bool) : (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => g x) ∘ toSphere L s =
      (g ∘ sphereChart s) ∘ L := rfl
  have hdiff (s : Bool) : Differentiable ℝ ((g ∘ sphereChart s) ∘ L) :=
    ((hgs s).comp L.contDiff).differentiable (by simp)
  -- critical points and their Hessians, read in a stereographic chart
  have hcrit (s : Bool) (z : EuclideanSpace ℝ (Fin 2)) : IsCriticalPoint (𝓡 2)
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => g x) (toSphere L s z) ↔
        fderiv ℝ (g ∘ sphereChart s) (L z) = 0 := by
    rw [isCriticalPoint_iff_comp_of_isLocalDiffeomorphAt (isLocalDiffeomorphAt_toSphere L s z)
      (hsm.mdifferentiableAt (by simp)), hcomp, and_iff_right (hdiff s z), L.comp_right_fderiv]
    refine ⟨fun h => ContinuousLinearMap.ext fun u => ?_, fun h => by rw [h]; rfl⟩
    simpa using DFunLike.congr_fun h (L.symm u)
  have hnondeg (s : Bool) (z : EuclideanSpace ℝ (Fin 2)) : IsNondegenerateCriticalPointB (𝓡 2)
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => g x) (toSphere L s z) ↔
        fderiv ℝ (g ∘ sphereChart s) (L z) = 0 ∧
          ∀ u, (∀ v, fderiv ℝ (fderiv ℝ (g ∘ sphereChart s)) (L z) u v = 0) → u = 0 := by
    rw [isNondegenerateCriticalPoint_iff_comp_of_isLocalDiffeomorphAt
      (isLocalDiffeomorphAt_toSphere L s z) (Filter.Eventually.of_forall fun x => hsm x), hcomp,
      and_iff_right (hdiff s z)]
    refine (SecondDerivative.nondegenerate_comp_iff (g := g ∘ sphereChart s) (ψ := L) (χ := L.symm)
      L.contDiff.contDiffAt L.symm.differentiableAt ((hgs s).contDiffAt.of_le (by norm_cast))
      (Filter.Eventually.of_forall L.symm_apply_apply)
      (Filter.Eventually.of_forall L.apply_symm_apply)).trans
        (and_congr_right fun _ => forall_congr' fun u => ?_)
    rw [← not_imp_not, not_not, not_exists]
    simp only [not_not]
  constructor
  · refine fun h => ⟨hsm, fun p hp => ?_⟩
    obtain ⟨s, y, -, hy⟩ := exists_mem_closedBall_sphereChart_eq (mem_sphere_zero_iff_norm.1 p.2)
    obtain rfl : toSphere L s (L.symm y) = p := Subtype.ext (by simpa [toSphere] using hy)
    exact (hnondeg s _).2 ⟨(hcrit s _).1 hp, h s _ ((hcrit s _).1 hp)⟩
  · intro h s y hy
    obtain ⟨z, rfl⟩ := L.surjective y
    exact ((hnondeg s z).1 (h.nondegenerate _ ((hcrit s z).2 hy))).2

end Published3.Links.SphereMorse
