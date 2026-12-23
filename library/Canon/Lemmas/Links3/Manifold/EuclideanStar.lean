import Canon.Lemmas.Manifold.HodgeDecomposition.Operator
import Canon.Lemmas.Manifold.HodgeStarFour
import Canon.Lemmas.Manifold.HodgeStarFrame
import Canon.Lemmas.Manifold.HodgeStarTopForms
import Canon.Lemmas.Riemannian.Warped
import Canon.Manifold.Orientation.Euclidean

/-!
# The star of the derivative of the star on Euclidean three-space

* `Published3.EuclideanStar.star_extDeriv_star_one_form`: for a one-form it is the divergence.
* `Published3.EuclideanStar.star_extDeriv_star_two_form`: for a two-form.
-/

open Module Manifold
open scoped Manifold ContDiff
open Riemannian (flatMetric)

namespace Published3.EuclideanStar

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The standard basis of Euclidean three-space. -/
noncomputable abbrev e (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-- The standard basis as a basis of a tangent space. -/
noncomputable def tangentBasis (x : E3) : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

theorem tangentBasis_apply (x : E3) (i : Fin 3) : tangentBasis x i = e i :=
  ((EuclideanSpace.basisFun (Fin 3) ℝ).coe_toBasis ▸ EuclideanSpace.basisFun_apply _ _ i :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i = e i)

theorem inner_tangentBasis (x : E3) (i j : Fin 3) :
    (flatMetric E3).inner x (tangentBasis x i) (tangentBasis x j) = if i = j then 1 else 0 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).inner_eq_ite i j

theorem orientation_tangentBasis (x : E3) :
    ((tangentBasis x).reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation =
      (Manifold.Orientation.euclidean 3).toFun x :=
  Basis.orientation_reindex _ _

/-- The star of a one-form on a pair of standard vectors. -/
theorem star_one_form (η : (x : E3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (x : E3)
    (i : Fin 3) : hodgeStar (flatMetric E3) (Manifold.Orientation.euclidean 3) 2 η x
      ![e (i + 1), e (i + 2)] = η x ![e i] := by
  have h := hodgeStar_one_form_apply_orthonormal_basis (flatMetric E3)
    (Manifold.Orientation.euclidean 3) finrank_euclideanSpace_fin (tangentBasis x)
    (inner_tangentBasis x) (orientation_tangentBasis x) η i
  simpa only [tangentBasis_apply] using h

/-- The star of a two-form on a standard vector. -/
theorem star_two_form (η : (x : E3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) (x : E3)
    (i : Fin 3) : hodgeStar (flatMetric E3) (Manifold.Orientation.euclidean 3) 1 η x
      ![e i] = η x ![e (i + 1), e (i + 2)] := by
  have h := hodgeStar_two_form_apply_orthonormal_basis (flatMetric E3)
    (Manifold.Orientation.euclidean 3) finrank_euclideanSpace_fin (tangentBasis x)
    (inner_tangentBasis x) (orientation_tangentBasis x) η i
  simpa only [tangentBasis_apply] using h

/-- The star of a three-form. -/
theorem star_three_form (η : (x : E3) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) (x : E3) :
    hodgeStar (flatMetric E3) (Manifold.Orientation.euclidean 3) 0 η x ![] =
      η x ![e 0, e 1, e 2] := by
  have h := hodgeStar_three_form_apply_orthonormal_basis (flatMetric E3)
    (Manifold.Orientation.euclidean 3) finrank_euclideanSpace_fin (tangentBasis x)
    (inner_tangentBasis x) (orientation_tangentBasis x) η
  simpa only [tangentBasis_apply] using h

/-- The derivative of the star of a smooth form, in terms of the coefficients `F` of the star. -/
theorem extDeriv_star_apply {k l : ℕ} {η : (x : E3) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡 3) η) (x : E3) (v : Fin (l + 1) → E3) (w : Fin (l + 1) → Fin l → E3)
    (F : Fin (l + 1) → E3 → ℝ) (hw : ∀ i, i.removeNth v = w i)
    (hF : ∀ i y, hodgeStar (flatMetric E3) (Manifold.Orientation.euclidean 3) l η y (w i) = F i y) :
    Manifold.extDeriv (𝓡 3) (hodgeStar (flatMetric E3) (Manifold.Orientation.euclidean 3) l η) x v =
      ∑ i : Fin (l + 1), (-1) ^ (i : ℕ) * fderiv ℝ (F i) x (v i) := by
  have h := (isSmoothForm_self_iff (E := E3) (V := ℝ) (k := l) _).1
    (hη.hodgeStar (g := flatMetric E3) (o := Manifold.Orientation.euclidean 3) l)
  refine ((congrArg (fun ζ : E3 [⋀^Fin (l + 1)]→L[ℝ] ℝ => ζ v)
    (congrFun (extDeriv_self (E := E3) (V := ℝ) (k := l) _) x)).trans
    (_root_.extDeriv_apply (h.differentiable (by simp) x) v)).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [← funext (hF i), hw i]
  simp
  rfl

/-- For a one-form the star of the derivative of the star is the divergence. -/
theorem star_extDeriv_star_one_form {η : (x : E3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡 3) η) (x : E3) :
    hodgeStar (flatMetric E3) (Manifold.Orientation.euclidean 3) 0 (Manifold.extDeriv (𝓡 3)
        (hodgeStar (flatMetric E3) (Manifold.Orientation.euclidean 3) 2 η)) x ![] =
      ∑ i, fderiv ℝ (fun y => η y ![e i]) x (e i) := by
  refine (star_three_form _ x).trans ((extDeriv_star_apply hη x ![e 0, e 1, e 2]
    ![![e 1, e 2], ![e 0, e 2], ![e 0, e 1]]
    ![fun y => η y ![e 0], fun y => -η y ![e 1], fun y => η y ![e 2]] (fun i => ?_)
    fun i y => ?_).trans ?_)
  · fin_cases i <;> funext j <;> fin_cases j <;> rfl
  · fin_cases i
    · exact star_one_form η y 0
    · exact (ContinuousAlternatingMap.apply_pair_swap (W := E3) _ _ _).trans
        (congrArg Neg.neg (star_one_form η y 1))
    · exact star_one_form η y 2
  · have h1 : fderiv ℝ (fun y : E3 => -η y ![e 1]) x = -fderiv ℝ (fun y => η y ![e 1]) x :=
      fderiv_fun_neg
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    change (-1) ^ 0 * fderiv ℝ (fun y => η y ![e 0]) x (e 0) +
      (-1) ^ 1 * fderiv ℝ (fun y : E3 => -η y ![e 1]) x (e 1) +
      (-1) ^ 2 * fderiv ℝ (fun y => η y ![e 2]) x (e 2) = _
    rw [h1, neg_apply]
    ring

/-- The star of the derivative of the star of a two-form. -/
theorem star_extDeriv_star_two_form {η : (x : E3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡 3) η) (x : E3) (i : Fin 3) :
    hodgeStar (flatMetric E3) (Manifold.Orientation.euclidean 3) 1 (Manifold.extDeriv (𝓡 3)
        (hodgeStar (flatMetric E3) (Manifold.Orientation.euclidean 3) 1 η)) x ![e i] =
      -∑ j, fderiv ℝ (fun y => η y ![e j, e i]) x (e j) := by
  have h1 : i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 ∧ i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i := by
    fin_cases i <;> decide
  refine (star_two_form _ x i).trans ((extDeriv_star_apply hη x ![e (i + 1), e (i + 2)]
    ![![e (i + 2)], ![e (i + 1)]]
    ![fun y => -η y ![e (i + 1), e i], fun y => η y ![e (i + 2), e i]] (fun j => ?_)
    fun j y => ?_).trans ?_)
  · fin_cases j <;> funext l <;> fin_cases l <;> rfl
  · fin_cases j
    · refine (star_two_form η y (i + 2)).trans ?_
      rw [h1.1, h1.2.1]
      exact ContinuousAlternatingMap.apply_pair_swap (W := E3) _ _ _
    · refine (star_two_form η y (i + 1)).trans ?_
      rw [h1.2.2.1, h1.2.2.2]
      rfl
  · have hs : ∀ G : Fin 3 → ℝ, ∑ j, G j = G i + G (i + 1) + G (i + 2) := fun G => by
      rw [Fin.sum_univ_three]
      fin_cases i
      · rfl
      · change _ = G 1 + G 2 + G 0
        ring
      · change _ = G 2 + G 0 + G 1
        ring
    have h2 : fderiv ℝ (fun y : E3 => -η y ![e (i + 1), e i]) x =
        -fderiv ℝ (fun y => η y ![e (i + 1), e i]) x := fderiv_fun_neg
    have h3 : (fun y => η y ![e i, e i]) = fun _ => 0 := funext fun y =>
      (η y).map_eq_zero_of_eq ![e i, e i] (i := 0) (j := 1) rfl (by decide)
    rw [Fin.sum_univ_two, hs, h3, fderiv_fun_const, Pi.zero_apply, zero_apply, zero_add]
    change (-1) ^ 0 * fderiv ℝ (fun y : E3 => -η y ![e (i + 1), e i]) x (e (i + 1)) +
      (-1) ^ 1 * fderiv ℝ (fun y => η y ![e (i + 2), e i]) x (e (i + 2)) = _
    rw [h2, neg_apply]
    ring

/-- The one-form `x₀ dxₗ`. -/
noncomputable def coordForm (l : Fin 3) (x : E3) : TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E3 ℝ (0 : Fin 1) (x 0 • EuclideanSpace.proj l)

theorem coordForm_apply (l i : Fin 3) (x : E3) :
    coordForm l x ![e i] = if i = l then x 0 else 0 := by
  change x 0 * e i l = _
  simp [eq_comm]

theorem isSmoothForm_coordForm (l : Fin 3) : IsSmoothForm (𝓡 3) (coordForm l) :=
  (isSmoothForm_self_iff (E := E3) (V := ℝ) (k := 1) _).2
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E3) (F := ℝ)
      (0 : Fin 1)).contDiff.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.smul contDiff_const))

/-- The derivative of the first coordinate. -/
theorem fderiv_coord (x v : E3) : fderiv ℝ (fun y : E3 => y 0) x v = v 0 := by
  rw [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.fderiv (f := fun y : E3 => y 0)]
  rfl

/-- The one-form `x₀ dx₀` has divergence one. -/
theorem divergence_coordForm (x : E3) :
    ∑ i, fderiv ℝ (fun y => coordForm 0 y ![e i]) x (e i) = 1 := by
  simp only [coordForm_apply]
  rw [Fin.sum_univ_three]
  simp [fderiv_coord]

/-- The same for the two-form `x₀ dx₀ ∧ dx₁`, the star of `x₀ dx₂`. -/
theorem divergence_star_coordForm (x : E3) :
    ∑ j, fderiv ℝ (fun y => hodgeStar (flatMetric E3) (Manifold.Orientation.euclidean 3) 2
      (coordForm 2) y ![e j, e 1]) x (e j) = 1 := by
  have h0 : (fun y => hodgeStar (flatMetric E3) (Manifold.Orientation.euclidean 3) 2
      (coordForm 2) y ![e 0, e 1]) = fun y => y 0 := funext fun y =>
    (star_one_form (coordForm 2) y 2).trans (by rw [coordForm_apply, if_pos rfl])
  have h1 : (fun y => hodgeStar (flatMetric E3) (Manifold.Orientation.euclidean 3) 2
      (coordForm 2) y ![e 1, e 1]) = fun y => 0 := funext fun y =>
    (hodgeStar (flatMetric E3) (Manifold.Orientation.euclidean 3) 2 (coordForm 2)
      y).map_eq_zero_of_eq ![e 1, e 1] (i := 0) (j := 1) rfl (by decide)
  have h2 : (fun y => hodgeStar (flatMetric E3) (Manifold.Orientation.euclidean 3) 2
      (coordForm 2) y ![e 2, e 1]) = fun y => 0 := funext fun y =>
    (ContinuousAlternatingMap.apply_pair_swap (W := E3) _ _ _).trans
      (neg_eq_zero.2 ((star_one_form (coordForm 2) y 0).trans
        (by rw [coordForm_apply, if_neg (by decide)])))
  rw [Fin.sum_univ_three, h0, h1, h2, fderiv_coord]
  simp

end Published3.EuclideanStar
