/-
Tangent vectors of real subspaces of `ℂ^d`, and vector fields along curves in `ℂ^d`.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Tangent vectors of real subspaces

The velocities at a point of the smooth curves in a real subspace of `ℂ^d` are the vectors of the
subspace, in particular for `ℝ^d`.
-/

namespace Published2.TangentPlanes

open Set HeegaardFloer

open scoped Manifold ContDiff

variable {d : ℕ}

/-- The velocities of the curves in a real subspace are its vectors. -/
theorem tangentVectors_submodule (L : Submodule ℝ (Fin d → ℂ)) {x : Fin d → ℂ} (hx : x ∈ L) :
    tangentVectors (L : Set (Fin d → ℂ)) x = (L : Set (Fin d → ℂ)) := by
  ext v
  constructor
  · rintro ⟨c, hc, hr, -, rfl⟩
    rw [mfderiv_eq_fderiv]
    have h1 : HasDerivAt c (deriv c 0) 0 :=
      ((contMDiff_iff_contDiff.1 hc).differentiable (by simp) 0).hasDerivAt
    refine (L.closed_of_finiteDimensional).mem_of_tendsto (hasDerivAt_iff_tendsto_slope.1 h1) ?_
    exact Filter.Eventually.of_forall fun t =>
      L.smul_mem _ (L.sub_mem (hr (mem_range_self t)) (hr (mem_range_self 0)))
  · intro hv
    refine ⟨fun t => x + t • v, contMDiff_iff_contDiff.2 (by fun_prop), ?_, by simp, ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact L.add_mem hx (L.smul_mem t hv)
    · rw [mfderiv_eq_fderiv]
      have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      exact h1.deriv

/-- The subspace `ℝ^d` of `ℂ^d`. -/
def realPlane (d : ℕ) : Submodule ℝ (Fin d → ℂ) where
  carrier := realVectors d
  add_mem' hv hw k := by simp [hv k, hw k]
  zero_mem' k := by simp
  smul_mem' r v hv k := by simp [hv k]

/-- The tangent vectors of `ℝ^d` are its vectors. -/
theorem tangentVectors_realVectors {x : Fin d → ℂ} (hx : x ∈ realVectors d) :
    tangentVectors (realVectors d) x = realVectors d :=
  tangentVectors_submodule (realPlane d) hx

/-- A field of vectors of `ℂ^d` that is smooth as a function is smooth along every curve. -/
theorem contMDiffOn_field {V : (Fin d → ℂ) → Fin d → ℂ} (hV : ContDiff ℝ ∞ V) {c : ℝ → Fin d → ℂ}
    {s : Set ℝ} (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ c s) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun t => (⟨c t, V (c t)⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ))) s :=
  (contMDiff_vectorSpace_iff_contDiff.2 hV).comp_contMDiffOn hc

end Published2.TangentPlanes
