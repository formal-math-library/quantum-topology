/-
The curl of one-forms with values in a bundle over a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormsParallel
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The curl

On an oriented Riemannian three-manifold the exterior derivative of a one-form is a one-form again,
with the components `∇ (i + 1) a (i + 2) - ∇ (i + 2) a (i + 1)`.  It is the image of the covariant
derivative under a linear map, which is parallel because rotations preserve the cross product.

## Main definitions

* `FurtherProofs.InstantonKnot.curlForm`: the linear map.
* `FurtherProofs.InstantonKnot.MetricBundle.curl`: the curl.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isParallel_curlForm`: the map is parallel.
* `FurtherProofs.InstantonKnot.MetricBundle.isSmooth_curl`: the curl of a smooth form is smooth.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The rows of a rotation of three-space are the cross products of the others. -/
theorem eq_mul_sub_mul_of_mem {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i m : Fin 3) :
    A i m = A (i + 1) (m + 1) * A (i + 2) (m + 2) - A (i + 1) (m + 2) * A (i + 2) (m + 1) := by
  have h := Matrix.mem_specialOrthogonalGroup_iff.1 hA
  have h2 : A * A.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 h.1
  have h1 : A.transpose = A.adjugate := by
    have h3 : A * A.adjugate = 1 := by rw [A.mul_adjugate, h.2, one_smul]
    calc A.transpose = A.transpose * (A * A.adjugate) := by rw [h3, mul_one]
      _ = A.adjugate := by rw [← mul_assoc, mul_eq_one_comm.1 h2, one_mul]
  have h4 : A i m = A.adjugate m i := congrFun (congrFun h1 m) i
  rw [h4, Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases m <;> simp <;> ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The antisymmetric part of a form with two indices in dimension three, as a one-form. -/
def curlForm : (PiLp 2 fun _ : Fin 3 => PiLp 2 fun _ : Fin 3 => V) →ₗ[ℝ]
    PiLp 2 fun _ : Fin 3 => V where
  toFun b := WithLp.toLp 2 fun i => b (i + 1) (i + 2) - b (i + 2) (i + 1)
  map_add' a b := by
    ext i
    simp only [PiLp.add_apply]
    abel
  map_smul' c b := by
    ext i
    simp [smul_sub]

@[simp]
theorem curlForm_apply (b : PiLp 2 fun _ : Fin 3 => PiLp 2 fun _ : Fin 3 => V) (i : Fin 3) :
    curlForm b i = b (i + 1) (i + 2) - b (i + 2) (i + 1) := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 3} [FiniteDimensional ℝ V]

namespace MetricBundle

variable (F : MetricBundle T V)

/-- **The antisymmetric part is parallel.** -/
theorem isParallel_curlForm : IsParallel F.forms.forms F.forms curlForm where
  turn {k x} hk b := by
    ext i
    have h (p q : Fin 3) : F.forms.forms.turn k x b p q =
        ∑ j, ∑ l, (T.turn k x p j * T.turn k x q l) • F.turn k x (b j l) := by
      rw [F.forms.forms_turn_apply]
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [PiLp.smul_apply, F.forms_turn_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ => smul_smul _ _ _
    have h2 := eq_mul_sub_mul_of_mem (T.turn_mem k x) i
    rw [curlForm_apply, h, h, F.forms_turn_apply]
    simp only [Fin.sum_univ_three, h2, curlForm_apply, map_sub]
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    module
  form {k x} hk i b := by
    ext j
    have h (p q : Fin 3) : F.forms.forms.form k i x b p q = F.form k i x (b p q) -
        ∑ m, T.connection k i x q m • b p m - ∑ m, T.connection k i x p m • b m q := by
      rw [F.forms.forms_form_apply, PiLp.sub_apply, F.forms_form_apply]
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      rfl
    have h0 (p : Fin 3) : T.connection k i x p p = 0 := by
      linarith [T.connection_swap k i p p x]
    rw [curlForm_apply, h, h, F.forms_form_apply]
    have h1 := T.connection_swap k i 1 0 x
    have h2 := T.connection_swap k i 2 0 x
    have h3 := T.connection_swap k i 2 1 x
    fin_cases j <;>
    · simp only [Fin.sum_univ_three, curlForm_apply, map_sub, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd, h0, h1, h2, h3]
      module

/-- The curl of a one-form. -/
def curl (a : M → PiLp 2 fun _ : Fin 3 => V) (x : M) : PiLp 2 fun _ : Fin 3 => V :=
  WithLp.toLp 2 fun i => F.extDeriv a (i + 1) (i + 2) x

theorem curl_apply (a : M → PiLp 2 fun _ : Fin 3 => V) (x : M) (i : Fin 3) :
    F.curl a x i = F.extDeriv a (i + 1) (i + 2) x := rfl

theorem curl_eq (a : M → PiLp 2 fun _ : Fin 3 => V) (x : M) :
    F.curl a x = curlForm (F.forms.gradient a x) := rfl

variable {F} in
/-- The curl of a smooth form is smooth. -/
theorem isSmooth_curl [FiniteDimensional ℝ E] {a : M → PiLp 2 fun _ : Fin 3 => V}
    (ha : F.forms.IsSmooth a) : F.forms.IsSmooth (F.curl a) := by
  rw [funext (F.curl_eq a)]
  exact F.isParallel_curlForm.isSmooth (isSmooth_gradient ha)

end MetricBundle

end FurtherProofs.InstantonKnot
