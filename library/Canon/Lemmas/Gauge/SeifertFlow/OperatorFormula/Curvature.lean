/-
The square of the twisted exterior derivative in low degrees.
-/
import Canon.Lemmas.Gauge.TwistedSignature.Basic
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth

/-!
# The curvature of a coefficient form

For a one-form `Φ` with values in the endomorphisms of `W`, applying `d_Φ` twice to a form of
degree zero or one multiplies it by the two-form `F = dΦ + Φ ∧ Φ`.

## Main results

* `Gauge.twistedExtDeriv_twice_zero`, `Gauge.twistedExtDeriv_twice_one`: the two formulas.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (Φ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W))

/-- The curvature `dΦ + Φ ∧ Φ` of a coefficient form, on two tangent vectors. -/
def twistedCurvature (x : M) (u v : TangentSpace I x) : W →L[ℝ] W :=
  Manifold.extDeriv I Φ x ![u, v] + (Φ x ![u]).comp (Φ x ![v]) - (Φ x ![v]).comp (Φ x ![u])

omit [IsManifold I ∞ M] in
/-- A one-form is determined by its values on single vectors. -/
theorem oneForm_ext {a b : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W}
    (h : ∀ (x : M) (u : TangentSpace I x), a x ![u] = b x ![u]) : a = b := by
  funext x
  ext v
  have hv : v = ![v 0] := by
    funext j
    fin_cases j
    rfl
  rw [hv, h]

/-- The values of the twisted derivative of a function. -/
theorem twistedExtDeriv_apply_vec1 (η : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] W) (x : M)
    (u : TangentSpace I x) :
    twistedExtDeriv Φ η x ![u] = Manifold.extDeriv I η x ![u] + Φ x ![u] (η x ![]) := by
  rw [twistedExtDeriv, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    Manifold.wedgeOne_apply_zero]
  rfl

/-- The values of the twisted derivative of a one-form. -/
theorem twistedExtDeriv_apply_vec2 (η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W) (x : M)
    (u v : TangentSpace I x) :
    twistedExtDeriv Φ η x ![u, v] = Manifold.extDeriv I η x ![u, v] +
      (Φ x ![u] (η x ![v]) - Φ x ![v] (η x ![u])) := by
  rw [twistedExtDeriv, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    Manifold.wedgeOne_apply_one]
  rfl

/-- The values of the twisted derivative of a two-form. -/
theorem twistedExtDeriv_apply_vec3 (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] W) (x : M)
    (u v w : TangentSpace I x) :
    twistedExtDeriv Φ η x ![u, v, w] = Manifold.extDeriv I η x ![u, v, w] +
      (Φ x ![u] (η x ![v, w]) - Φ x ![v] (η x ![u, w]) + Φ x ![w] (η x ![u, v])) := by
  rw [twistedExtDeriv, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    Manifold.wedgeOne_apply_two]
  rfl

variable {Φ}

/-- **`d_Φ` twice on a function** multiplies it by the curvature. -/
theorem twistedExtDeriv_twice_zero (hΦ : Manifold.IsSmoothForm I Φ)
    {h : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] W} (hh : Manifold.IsSmoothForm I h)
    (x : M) (u v : TangentSpace I x) :
    twistedExtDeriv Φ (twistedExtDeriv Φ h) x ![u, v] = twistedCurvature Φ x u v (h x ![]) := by
  obtain ⟨f, hf⟩ : ∃ f : M → W, f = fun y => h y ![] := ⟨_, rfl⟩
  have he : h = fun y =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y) := by
    funext y
    ext w
    rw [hf]
    exact congrArg (h y) (Subsingleton.elim w _)
  have hfs : ContMDiff I 𝓘(ℝ, W) ∞ f :=
    (Manifold.isSmoothForm_constOfIsEmpty_iff f).1 (he ▸ hh)
  have hfd : MDifferentiableAt I 𝓘(ℝ, W) f x := (hfs x).mdifferentiableAt (by simp)
  have hw : Manifold.wedgeOne I (ContinuousLinearMap.id ℝ (W →L[ℝ] W)) Φ h = fun y =>
      (ContinuousLinearMap.apply ℝ W (f y)).compContinuousAlternatingMap (Φ y) :=
    oneForm_ext fun y w => by
      rw [Manifold.wedgeOne_apply_zero, hf]
      rfl
  have hs : twistedExtDeriv Φ h = Manifold.extDeriv I h +
      Manifold.wedgeOne I (ContinuousLinearMap.id ℝ (W →L[ℝ] W)) Φ h := rfl
  rw [twistedExtDeriv_apply_vec2, twistedExtDeriv_apply_vec1, twistedExtDeriv_apply_vec1, hs,
    Manifold.extDeriv_add hh.extDeriv (Manifold.IsSmoothForm.wedgeOne _ hΦ hh),
    Manifold.extDeriv_extDeriv hh, hw, zero_add,
    Manifold.extDeriv_bilinear_comp_apply _ hfd (hΦ.differentiableWithinAt x)]
  have hd : ∀ w : TangentSpace I x, Manifold.extDeriv I h x ![w] =
      NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, W) f x w) := fun w => by
    conv_lhs => rw [he]
    exact Manifold.extDeriv_constOfIsEmpty_apply f x hfd w
  have r0 : Fin.removeNth (0 : Fin 2) ![u, v] = ![v] := by
    funext j
    fin_cases j
    rfl
  have r1 : Fin.removeNth (1 : Fin 2) ![u, v] = ![u] := by
    funext j
    fin_cases j
    rfl
  rw [Fin.sum_univ_two, r0, r1, hd, hd]
  simp [twistedCurvature, hf]
  abel

/-- **`d_Φ` twice on a one-form** is the product with the curvature. -/
theorem twistedExtDeriv_twice_one (hΦ : Manifold.IsSmoothForm I Φ)
    {β : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W} (hβ : Manifold.IsSmoothForm I β)
    (x : M) (u v w : TangentSpace I x) :
    twistedExtDeriv Φ (twistedExtDeriv Φ β) x ![u, v, w] =
      twistedCurvature Φ x u v (β x ![w]) - twistedCurvature Φ x u w (β x ![v]) +
        twistedCurvature Φ x v w (β x ![u]) := by
  have hs : twistedExtDeriv Φ β = Manifold.extDeriv I β +
      Manifold.wedgeOne I (ContinuousLinearMap.id ℝ (W →L[ℝ] W)) Φ β := rfl
  rw [twistedExtDeriv_apply_vec3, twistedExtDeriv_apply_vec2, twistedExtDeriv_apply_vec2,
    twistedExtDeriv_apply_vec2, hs,
    Manifold.extDeriv_add hβ.extDeriv (Manifold.IsSmoothForm.wedgeOne _ hΦ hβ),
    Manifold.extDeriv_extDeriv hβ, zero_add, Manifold.extDeriv_wedgeOne_apply_one _ hΦ hβ]
  simp only [twistedCurvature, ContinuousLinearMap.id_apply, map_add, map_sub, add_apply,
    sub_apply, ContinuousLinearMap.comp_apply]
  abel

end Gauge

end
