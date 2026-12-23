/-
One-forms on Euclidean three-space and their exterior derivative.
-/
import Canon.Lemmas.Links3.Manifold.EuclideanStar
import Canon.Published3.Manifold.Codifferential

/-!
# One-forms on Euclidean three-space

The exterior derivative and the codifferential in terms of the coefficients of a form, and the
one-forms `x₀² dxₗ`, which serve as examples for the Laplacian.

## Main results

* `Published2.HodgeTheory.extDeriv_one_form`: the exterior derivative.
* `Published2.HodgeTheory.codifferential_one_form`, `Published2.HodgeTheory.codifferential_two_form`:
  the codifferential.
* `Published2.HodgeTheory.fderiv_fderiv_squareForm`: second derivatives of the coefficients of
  `x₀² dxₗ`.
-/

open Published3.EuclideanStar (E3 e fderiv_coord)
open scoped Manifold ContDiff

noncomputable section

namespace Published2.HodgeTheory

/-- The exterior derivative of a smooth one-form on Euclidean three-space. -/
theorem extDeriv_one_form {η : (x : E3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothForm (𝓡 3) η) (x : E3) (i j : Fin 3) :
    Manifold.extDeriv (𝓡 3) η x ![e j, e i] =
      fderiv ℝ (fun y => η y ![e i]) x (e j) - fderiv ℝ (fun y => η y ![e j]) x (e i) := by
  have h := (Manifold.isSmoothForm_self_iff (E := E3) (V := ℝ) (k := 1) η).1 hη
  refine (congrArg (fun ζ : E3 [⋀^Fin 2]→L[ℝ] ℝ => ζ ![e j, e i])
    (congrFun (Manifold.extDeriv_self (E := E3) (V := ℝ) (k := 1) η) x)).trans
    ((extDeriv_apply (h.differentiable (by simp) x) _).trans ?_)
  have h0 : (0 : Fin 2).removeNth ![e j, e i] = ![e i] := funext fun k => by fin_cases k; rfl
  have h1 : (1 : Fin 2).removeNth ![e j, e i] = ![e j] := funext fun k => by fin_cases k; rfl
  rw [Fin.sum_univ_two, h0, h1]
  simp [sub_eq_add_neg]
  rfl

/-- The codifferential of a smooth one-form on Euclidean three-space is minus its divergence. -/
theorem codifferential_one_form {η : (x : E3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothForm (𝓡 3) η) (x : E3) :
    Published3.codifferential (Riemannian.flatMetric E3) (Manifold.Orientation.euclidean 3) η x ![] =
      -∑ i, fderiv ℝ (fun y => η y ![e i]) x (e i) := by
  rw [← Published3.EuclideanStar.star_extDeriv_star_one_form hη, Published3.codifferential,
    finrank_euclideanSpace_fin, show (-1 : ℝ) ^ (3 * 0 + 1) = -1 by norm_num, neg_one_smul]
  rfl

/-- The codifferential of a smooth two-form on Euclidean three-space. -/
theorem codifferential_two_form {η : (x : E3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothForm (𝓡 3) η) (x : E3) (i : Fin 3) :
    Published3.codifferential (Riemannian.flatMetric E3) (Manifold.Orientation.euclidean 3) η x
      ![e i] = -∑ j, fderiv ℝ (fun y => η y ![e j, e i]) x (e j) := by
  rw [← Published3.EuclideanStar.star_extDeriv_star_two_form hη, Published3.codifferential,
    finrank_euclideanSpace_fin, show (-1 : ℝ) ^ (3 * 1 + 1) = 1 by norm_num, one_smul]

/-- The one-form `x₀² dxₗ` on Euclidean three-space. -/
def squareForm (l : Fin 3) (x : E3) : TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E3 ℝ (0 : Fin 1) (x 0 ^ 2 • EuclideanSpace.proj l)

/-- The coefficients of `x₀² dxₗ`. -/
theorem squareForm_apply (l i : Fin 3) (x : E3) :
    squareForm l x ![e i] = if i = l then x 0 ^ 2 else 0 := by
  change x 0 ^ 2 * e i l = _
  simp [eq_comm]

/-- The form `x₀² dxₗ` is smooth. -/
theorem isSmoothForm_squareForm (l : Fin 3) : Manifold.IsSmoothForm (𝓡 3) (squareForm l) :=
  (Manifold.isSmoothForm_self_iff (E := E3) (V := ℝ) (k := 1) _).2
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E3) (F := ℝ)
      (0 : Fin 1)).contDiff.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2).smul contDiff_const))

/-- The derivatives of the coefficients of `x₀² dxₗ`. -/
theorem fderiv_squareForm (l i : Fin 3) (x v : E3) :
    fderiv ℝ (fun y => squareForm l y ![e i]) x v = if i = l then 2 * v 0 * x 0 else 0 := by
  simp only [squareForm_apply]
  split_ifs
  · rw [((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.pow 2).fderiv
      (f := fun y : E3 => y 0 ^ 2)]
    simp
    ring
  · simp

/-- The second derivatives of the coefficients of `x₀² dxₗ`. -/
theorem fderiv_fderiv_squareForm (l i : Fin 3) (x v w : E3) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => squareForm l z ![e i]) y v) x w =
      if i = l then 2 * v 0 * w 0 else 0 := by
  simp only [fderiv_squareForm]
  split_ifs
  · rw [((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_mul (2 * v 0)).fderiv
      (f := fun y : E3 => 2 * v 0 * y 0)]
    rfl
  · simp

end Published2.HodgeTheory

end
