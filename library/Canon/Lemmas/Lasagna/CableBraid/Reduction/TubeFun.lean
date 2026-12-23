/-
Tubes of links of the 3-sphere as maps to 4-space.
-/
import Canon.Lasagna.Cable
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tubes in 4-space

The parametrisation of a tube of a link in the 3-sphere, read as a map of `ℝ × ℂ` to `ℝ⁴`: its
differential is injective, the parallels and the fields along them are given by it, and scaling
by the time gives the vectors of the moving strands of a braid cobordism.

## Main definitions and results

* `Lasagna.tubeFun T i`: the map.
* `Lasagna.radialField_parallelField`: the fields of moving strands.
-/

open scoped Manifold ContDiff
open Metric Module

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  (T : Knot.Tube L) (i : Fin m)

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The tube of the `i`-th component as a map to `ℝ⁴`. -/
def tubeFun (x : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) := T i x

theorem norm_tubeFun (x : ℝ × ℂ) : ‖tubeFun T i x‖ = 1 :=
  norm_eq_of_mem_sphere _

theorem contDiff_tubeFun : ContDiff ℝ ∞ (tubeFun T i) := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ (tubeFun T i) :=
    contMDiff_coe_sphere.comp (T.contMDiff i)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiff

theorem tubeFun_periodic (t : ℝ) (w : ℂ) (n : ℤ) :
    tubeFun T i (t + n * (2 * Real.pi), w) = tubeFun T i (t, w) :=
  (show Function.Periodic (fun s => tubeFun T i (s, w)) (2 * Real.pi) from fun s =>
    congrArg Subtype.val (T.periodic i s w)).int_mul n t

/-- The differential of the map is that of the tube followed by the inclusion of the sphere. -/
theorem fderiv_tubeFun (x v : ℝ × ℂ) :
    fderiv ℝ (tubeFun T i) x v =
      mfderiv (𝓡 3) (𝓡 4) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        EuclideanSpace ℝ (Fin 4)) (T i x)
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) x v) := by
  have h := (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) (T i x)).hasMFDerivAt.comp
    x (((T.contMDiff i).mdifferentiable (by simp)) x).hasMFDerivAt
  have h' : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (tubeFun T i) x
      (fderiv ℝ (tubeFun T i) x) := by
    have := ((contDiff_tubeFun T i).differentiable (by simp) x).hasFDerivAt.hasMFDerivAt
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact this
  exact DFunLike.congr_fun (hasMFDerivAt_unique h' h) v

theorem injective_fderiv_tubeFun (x : ℝ × ℂ) : Function.Injective (fderiv ℝ (tubeFun T i) x) := by
  intro u v h
  rw [fderiv_tubeFun, fderiv_tubeFun] at h
  exact T.mfderiv_injective i x (injective_mvfderiv_subtypeVal_sphere (T i x) h)

/-- The radius of a point of a moving parallel changes with the time only. -/
theorem inner_tubeFun_fderiv (x v : ℝ × ℂ) :
    inner ℝ (tubeFun T i x) (fderiv ℝ (tubeFun T i) x v) = (0 : ℝ) := by
  have h := (((contDiff_tubeFun T i).differentiable (by simp) x).hasFDerivAt).norm_sq
  have e : (fun y => ‖tubeFun T i y‖ ^ 2) = fun _ => (1 : ℝ) := by
    funext y
    rw [norm_tubeFun, one_pow]
  rw [e] at h
  have h2 := DFunLike.congr_fun (h.unique (hasFDerivAt_const (1 : ℝ) x)) v
  simpa using h2

/-- The vectors of the fields of moving strands. -/
theorem radialField_parallelField (ρ t : ℝ) (p w : ℂ) :
    radialField ρ (T.parallelField p w i t) =
      ⟨ρ • tubeFun T i (t, p), ρ • fderiv ℝ (tubeFun T i) (t, p) ((0 : ℝ), w)⟩ := by
  rw [fderiv_tubeFun]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  exact DFunLike.congr_fun (((hasFDerivAt_id (𝕜 := ℝ) (tubeFun T i (t, p))).const_smul
    ρ).hasMFDerivAt).mfderiv _

end Lasagna

end
