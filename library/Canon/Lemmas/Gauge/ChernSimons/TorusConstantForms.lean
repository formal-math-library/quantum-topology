/-
Constant one-forms and three-forms on the flat three-torus.
-/
import Canon.Lemmas.Gauge.ChernSimons.Components

/-!
# Constant forms on the flat three-torus

* `Gauge.torusRealForm r a`: the real one-form `r dx_a`.
* `Gauge.extDeriv_torusDiagonal`: connections with constant components are closed one-forms.
* `Gauge.integral_flatTorus_constant`: a constant three-form integrates to its value on the
  standard frame.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open MeasureTheory Manifold Matrix

noncomputable section

namespace Gauge

variable {n : ℕ}

/-- The real one-form `r dx_a` on the flat torus. -/
def torusRealForm (r : ℝ) (a : Fin 3) (q : FlatTorus 3) :
    TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)
    (r • (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))

/-- A connection with constant components on the flat torus is closed as a one-form. -/
theorem extDeriv_torusDiagonal (T : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (c : Fin 3 → ℂ)
    (q : FlatTorus 3) (u v : TangentSpace (𝓡 3) q) :
    Manifold.extDeriv (𝓡 3) (Connection.torusDiagonal T c).toFun q ![u, v] = 0 := by
  obtain ⟨z, rfl⟩ : ∃ z, FlatTorus.proj z = q := FlatTorus.proj_surjective q
  refine (Connection.extDeriv_pullbackFlatTorus _ z u v).trans ?_
  rw [Connection.torusDiagonal, Connection.pullbackFlatTorus_flatTorusLinear]
  refine (Connection.extDeriv_ofContDiff_apply (fun _ => diagLinear fun a => c a • T a)
    contDiff_const (fun _ _ => mem_lieAlgebra_top _) z u v).trans ?_
  simp
  exact sub_self 0

/-- A constant three-form on the flat torus integrates to its value on the standard frame. -/
theorem integral_flatTorus_constant
    (α : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] ℂ)
    (K : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℂ)
    (h : ∀ z u v x : EuclideanSpace ℝ (Fin 3), FlatTorus.pullback α z ![u, v, x] = K ![u, v, x]) :
    Manifold.integral (𝓡 3) (FlatTorus.orientation 3) α =
      K ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] := by
  have hf : FlatTorus.pullback α = fun _ => K := by
    funext z
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [eq_vecCons_three v]
    exact h z _ _ _
  rw [Manifold.integral_flatTorus_of_continuous 3 (hf ▸ continuous_const), hf]
  rw [setIntegral_const, measureReal_def, Manifold.volume_unitCube, ENNReal.toReal_one, one_smul,
    single_eq_vecCons]

end Gauge
