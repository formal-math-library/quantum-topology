/-
The product of self-dual two-forms with one-forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Values

/-!
# The product of self-dual two-forms with one-forms

On an oriented Riemannian four-manifold the self-dual two-forms act on the one-forms as the
imaginary quaternions act on the quaternions.  They act in the same way on the values of the
operator `(d*, d⁺)`, and both products are parallel.

## Main definition

* `FurtherProofs.InstantonKnot.formProduct`: the product.

## Main results

* `FurtherProofs.InstantonKnot.formProduct_formProduct`: a self-dual two-form of length one is a
  complex structure.
* `FurtherProofs.InstantonKnot.valueSymbol_formProduct`: the product commutes with the symbol of
  the operator.
* `FurtherProofs.InstantonKnot.MetricBundle.isParallelPairing_formProduct`,
  `FurtherProofs.InstantonKnot.MetricBundle.isParallelPairing_formProduct_values`: the product is
  parallel.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The matrix of the product with a pair of a function and a self-dual two-form. -/
def productMatrix (w : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i k => ∑ j, w j * symbolMatrix k j i

theorem symbolMatrix_mul_productMatrix (k : Fin 4) (w : Fin 4 → ℝ) :
    symbolMatrix k * productMatrix w = productMatrix w * symbolMatrix k := by
  ext i j
  simp only [Matrix.mul_apply, productMatrix, Fin.sum_univ_four]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [symbolMatrix]

/-- The product in a turned frame. -/
theorem mul_productMatrix {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (w : Fin 4 → ℝ) :
    R * productMatrix w = productMatrix ((PropertyP.valueTurn R).mulVec w) * R := by
  set Q := PropertyP.valueTurn R
  have hQ : Q.transpose * Q = 1 := mul_eq_one_comm.1 (valueTurn_mul_transpose hR)
  have hRR : R * R.transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1 (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1
  ext i l
  have h1 : ∑ k, R k l • symbolMatrix k = Q * symbolMatrix l * R.transpose := by
    rw [valueTurn_mul_symbolMatrix hR, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.smul_mul, Matrix.mul_assoc, hRR, mul_one]
  have h2 (u : Fin 4 → ℝ) : ∑ k, R k l * ∑ j, u j * symbolMatrix k j i =
      Matrix.vecMul u (∑ k, R k l • symbolMatrix k) i := by
    simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h3 : (productMatrix (Q.mulVec w) * R) i l =
      Matrix.vecMul (Q.mulVec w) (Q * symbolMatrix l * R.transpose) i := by
    rw [← h1, ← h2, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h3, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hQ, one_mul, ← Matrix.vecMul_vecMul, Matrix.mul_apply]
  simp only [Matrix.vecMul, dotProduct, Matrix.transpose_apply, productMatrix]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The product on the values in a turned frame. -/
theorem valueTurn_mul_productMatrix {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (w : Fin 4 → ℝ) :
    PropertyP.valueTurn R * productMatrix w =
      productMatrix ((PropertyP.valueTurn R).mulVec w) * PropertyP.valueTurn R := by
  set u := (PropertyP.valueTurn R).mulVec w with hu
  rw [valueTurn_eq_sum hR, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, mul_productMatrix hR, ← hu,
    ← Matrix.mul_assoc, symbolMatrix_mul_productMatrix, Matrix.mul_assoc]

/-- The derivative of the product in a turned frame. -/
theorem productMatrix_valueForm {c : Matrix (Fin 4) (Fin 4) ℝ} (hc : ∀ i j, c i j = -c j i)
    (w : Fin 4 → ℝ) : productMatrix ((valueForm c).mulVec w) =
      c * productMatrix w - productMatrix w * c := by
  have h0 (i) : c i i = 0 := by linarith [hc i i]
  have h1 := hc 1 0
  have h2 := hc 2 0
  have h3 := hc 3 0
  have h4 := hc 2 1
  have h5 := hc 3 1
  have h6 := hc 3 2
  ext i l
  simp only [productMatrix, valueForm, Matrix.mulVec, dotProduct, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases l <;>
    simp [symbolMatrix, h0, h1, h2, h3, h4, h5, h6] <;> ring

theorem productMatrix_valueForm' {c : Matrix (Fin 4) (Fin 4) ℝ} (hc : ∀ i j, c i j = -c j i)
    (w : Fin 4 → ℝ) : productMatrix ((valueForm c).mulVec w) =
      valueForm c * productMatrix w - productMatrix w * valueForm c := by
  rw [productMatrix_valueForm hc, valueForm, Matrix.sub_mul, Matrix.mul_sub, Finset.sum_mul,
    Finset.mul_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, symbolMatrix_mul_productMatrix]
  abel

variable (V) in
/-- The product of pairs of a function and a self-dual two-form with one-forms. -/
def formProduct : (PiLp 2 fun _ : Fin 4 => ℝ) →ₗ[ℝ] (PiLp 2 fun _ : Fin 4 => V) →ₗ[ℝ]
    PiLp 2 fun _ : Fin 4 => V :=
  LinearMap.mk₂ ℝ (fun w a => WithLp.toLp 2 fun i => ∑ k, productMatrix w i k • a k)
    (fun w w' a => PiLp.ext fun i => by
      simp [productMatrix, add_mul, add_smul, Finset.sum_add_distrib])
    (fun c w a => PiLp.ext fun i => by
      simp [productMatrix, mul_assoc, ← Finset.mul_sum, mul_smul, Finset.smul_sum])
    (fun w a a' => PiLp.ext fun i => by simp [Finset.sum_add_distrib])
    fun c w a => PiLp.ext fun i => by simp [Finset.smul_sum, smul_comm c]

theorem formProduct_apply (w : PiLp 2 fun _ : Fin 4 => ℝ) (a : PiLp 2 fun _ : Fin 4 => V)
    (i : Fin 4) : formProduct V w a i = ∑ k, productMatrix w i k • a k := rfl

/-- **Self-dual two-forms** are complex structures up to their length. -/
theorem formProduct_formProduct {w : PiLp 2 fun _ : Fin 4 => ℝ} (hw : w 0 = 0)
    (a : PiLp 2 fun _ : Fin 4 => V) : formProduct V w (formProduct V w a) = -(‖w‖ ^ 2 • a) := by
  have h : ‖w‖ ^ 2 = w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, hw]
    simp
  rw [h]
  ext i
  simp only [formProduct_apply, productMatrix, Fin.sum_univ_four, hw]
  fin_cases i <;> simp [symbolMatrix] <;> module

/-- **The product commutes with the symbol** of the operator `(d*, d⁺)`. -/
theorem valueSymbol_formProduct (w : PiLp 2 fun _ : Fin 4 => ℝ) (k : Fin 4)
    (a : PiLp 2 fun _ : Fin 4 => V) :
    valueSymbol V k (formProduct V w a) = formProduct V w (valueSymbol V k a) := by
  have h (i : Fin 4) : ∑ j, (symbolMatrix k * productMatrix w) i j • a j =
      ∑ j, (productMatrix w * symbolMatrix k) i j • a j := by
    rw [symbolMatrix_mul_productMatrix]
  refine PiLp.ext fun i => ?_
  refine (sum_smul_sum_smul (symbolMatrix k) (productMatrix w) a i).trans ((h i).trans ?_)
  exact (sum_smul_sum_smul (productMatrix w) (symbolMatrix k) a i).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} [FiniteDimensional ℝ V]
  (F : MetricBundle T V)

namespace MetricBundle

omit [FiniteDimensional ℝ V] in
private theorem turn_formProduct {A : Matrix (Fin 4) (Fin 4) ℝ} {w w' : PiLp 2 fun _ : Fin 4 => ℝ}
    (h : A * productMatrix w = productMatrix w' * A) (L : V →ₗ[ℝ] V)
    (a : PiLp 2 fun _ : Fin 4 => V) (i : Fin 4) :
    ∑ j, A i j • L (formProduct V w a j) = ∑ j, productMatrix w' i j • ∑ m, A j m • L (a m) := by
  have h1 (j : Fin 4) : L (formProduct V w a j) = ∑ k, productMatrix w j k • L (a k) := by
    rw [formProduct_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  simp only [h1]
  rw [sum_smul_sum_smul, sum_smul_sum_smul, h]

omit [FiniteDimensional ℝ V] in
private theorem form_formProduct {c : Matrix (Fin 4) (Fin 4) ℝ} {w w' : PiLp 2 fun _ : Fin 4 => ℝ}
    (h : productMatrix w' = productMatrix w * c - c * productMatrix w) (L : V →ₗ[ℝ] V)
    (a : PiLp 2 fun _ : Fin 4 => V) (j : Fin 4) :
    L (formProduct V w a j) - ∑ m, c j m • formProduct V w a m = formProduct V w' a j +
      ∑ l, productMatrix w j l • (L (a l) - ∑ m, c l m • a m) := by
  have h1 : L (formProduct V w a j) = ∑ k, productMatrix w j k • L (a k) := by
    rw [formProduct_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  have h2 := sum_smul_sum_smul c (productMatrix w) a j
  have h3 := sum_smul_sum_smul (productMatrix w) c a j
  have h4 : formProduct V w' a j = ∑ l, (productMatrix w * c) j l • a l -
      ∑ l, (c * productMatrix w) j l • a l := by
    rw [formProduct_apply, h, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => sub_smul _ _ _
  simp only [smul_sub, Finset.sum_sub_distrib, h1, h3, h4]
  rw [← h2]
  simp only [formProduct_apply]
  abel

private theorem productMatrix_form {c : Matrix (Fin 4) (Fin 4) ℝ} (w : PiLp 2 fun _ : Fin 4 => ℝ)
    {w' : PiLp 2 fun _ : Fin 4 => ℝ} (h : ∀ j, w' j = -∑ m, c j m * w m) :
    productMatrix w' = -productMatrix (c.mulVec w) := by
  ext i k
  simp [productMatrix, h, Matrix.mulVec, dotProduct]

/-- **The product with one-forms is parallel.** -/
theorem isParallelPairing_formProduct :
    IsParallelPairing (trivial T ℝ).values F.forms F.forms (formProduct V) where
  turn {k x} _ w a := PiLp.ext fun i => by
    refine turn_formProduct (w' := (trivial T ℝ).values.turn k x w) ?_
      (F.turn k x).toLinearEquiv.toLinearMap a i
    exact mul_productMatrix (T.turn_mem k x) w
  form {k x} _ i w a := PiLp.ext fun j => by
    refine form_formProduct (w' := (trivial T ℝ).values.form k i x w) ?_ (F.form k i x) a j
    rw [productMatrix_form w (c := valueForm (T.connection k i x)) fun j =>
      ((trivial T ℝ).values_form_apply k i x w j).trans (zero_sub _),
      productMatrix_valueForm fun i' j => T.connection_swap k i i' j x, neg_sub]

/-- **The product with the values of the operator is parallel.** -/
theorem isParallelPairing_formProduct_values :
    IsParallelPairing (trivial T ℝ).values F.values F.values (formProduct V) where
  turn {k x} _ w a := PiLp.ext fun i => by
    refine turn_formProduct (w' := (trivial T ℝ).values.turn k x w) ?_
      (F.turn k x).toLinearEquiv.toLinearMap a i
    exact valueTurn_mul_productMatrix (T.turn_mem k x) w
  form {k x} _ i w a := PiLp.ext fun j => by
    refine form_formProduct (w' := (trivial T ℝ).values.form k i x w) ?_ (F.form k i x) a j
    rw [productMatrix_form w (c := valueForm (T.connection k i x)) fun j =>
      ((trivial T ℝ).values_form_apply k i x w j).trans (zero_sub _),
      productMatrix_valueForm' fun i' j => T.connection_swap k i i' j x, neg_sub]
    rfl

end MetricBundle

end FurtherProofs.InstantonKnot
