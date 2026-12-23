/-
Second order differential operators given by vector fields.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Kernel.FieldDerivative

/-!
# Second order operators given by vector fields

For vector fields `W i` on a manifold and complex functions `A i j`, `B i` and `c` the operator
`s ↦ ∑ W_i (A_ij W_j s) + ∑ B_i W_i s + c s` on complex functions is linear, depends smoothly on
parameters, and has order two, with symbol `∑ A_ij W_i ⊗ W_j`.

## Main definitions and results

* `FurtherTheory.Faithful.secondOrderOperator`: the operator.
* `FurtherTheory.Faithful.contMDiff_secondOrderOperator`: smoothness in parameters.
* `FurtherTheory.Faithful.secondOrderOperator_comp`: the operator commutes with the maps that
  preserve the fields and the coefficients.
* `FurtherTheory.Faithful.secondOrderOperator_mul_of_zero`: its value on a product with a function
  that vanishes to second order.
-/

open Manifold Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  {ι : Type*} [Fintype ι]

/-- The operator `∑ W_i (A_ij W_j) + ∑ B_i W_i + c` on complex functions. -/
def secondOrderOperator (W : ι → Π x : X, TangentSpace (𝓡 n) x) (A : ι → ι → X → ℂ)
    (B : ι → X → ℂ) (c : X → ℂ) (s : X → ℂ) (x : X) : ℂ :=
  ∑ i, fieldDeriv (W i) (fun y => ∑ j, A i j y * fieldDeriv (W j) s y) x +
    ∑ i, B i x * fieldDeriv (W i) s x + c x * s x

section Derivative

variable (W : Π x : X, TangentSpace (𝓡 n) x) {x : X}

/-- The derivative along a field of a sum of two functions. -/
theorem fieldDeriv_add {f f' : X → ℂ} (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℂ) f x)
    (hf' : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℂ) f' x) :
    fieldDeriv W (fun y => f y + f' y) x = fieldDeriv W f x + fieldDeriv W f' x :=
  congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ => L (W x))
    (hf.hasMFDerivAt.add hf'.hasMFDerivAt).mfderiv

/-- The derivative along a field of a constant. -/
theorem fieldDeriv_const {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (a : G) :
    fieldDeriv W (fun _ => a) x = 0 :=
  congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] G => L (W x))
    (hasMFDerivAt_const (I := 𝓡 n) (I' := 𝓘(ℝ, G)) a x).mfderiv

/-- The derivative along a field of a sum. -/
theorem fieldDeriv_sum {κ : Type*} (s : Finset κ) {f : κ → X → ℂ}
    (hf : ∀ i, MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℂ) (f i) x) :
    fieldDeriv W (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, fieldDeriv W (f i) x := by
  classical
  have h : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℂ) (fun y => ∑ i ∈ s, f i y) x ∧
      fieldDeriv W (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, fieldDeriv W (f i) x := by
    induction s using Finset.induction_on with
    | empty => simpa using ⟨mdifferentiableAt_const, fieldDeriv_const W 0⟩
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ⟨(hf i).add ih.1, by rw [fieldDeriv_add W (hf i) ih.1, ih.2]⟩
  exact h.2

end Derivative

/-- The derivative along a field of a function composed with a smooth map that carries the field to
another one. -/
theorem fieldDeriv_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W W' : Π x : X, TangentSpace (𝓡 n) x} {Φ : X → X} {f : X → G} {x : X}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, G) f (Φ x)) (hΦ : MDifferentiableAt (𝓡 n) (𝓡 n) Φ x)
    (hW : mfderiv (𝓡 n) (𝓡 n) Φ x (W x) = W' (Φ x)) :
    fieldDeriv W (fun y => f (Φ y)) x = fieldDeriv W' f (Φ x) :=
  (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] G => L (W x)) (mfderiv_comp x hf hΦ)).trans
    (congrArg (mfderiv (𝓡 n) 𝓘(ℝ, G) f (Φ x)) hW)

variable [IsManifold (𝓡 n) ∞ X] {W : ι → Π x : X, TangentSpace (𝓡 n) x}
  (hW : ∀ i, ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, W i x⟩ : TangentBundle (𝓡 n) X))

include hW

/-- The operator applied to a smooth family of functions, with coefficients depending smoothly on
the parameter, gives a smooth family. -/
theorem contMDiff_secondOrderOperator {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : ι → ι → P × X → ℂ} (hA : ∀ i j, ContMDiff (𝓘(ℝ, P).prod (𝓡 n)) 𝓘(ℝ, ℂ) ∞ (A i j))
    {B : ι → P × X → ℂ} (hB : ∀ i, ContMDiff (𝓘(ℝ, P).prod (𝓡 n)) 𝓘(ℝ, ℂ) ∞ (B i))
    {c : P × X → ℂ} (hc : ContMDiff (𝓘(ℝ, P).prod (𝓡 n)) 𝓘(ℝ, ℂ) ∞ c) {s : P × X → ℂ}
    (hs : ContMDiff (𝓘(ℝ, P).prod (𝓡 n)) 𝓘(ℝ, ℂ) ∞ s) :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 n)) 𝓘(ℝ, ℂ) ∞ fun q : P × X =>
      secondOrderOperator W (fun i j y => A i j (q.1, y)) (fun i y => B i (q.1, y))
        (fun y => c (q.1, y)) (fun y => s (q.1, y)) q.2 :=
  ((contMDiff_finsetSum fun i _ => contMDiff_fieldDeriv_family
    (contMDiff_finsetSum fun j _ => contMDiff_complex_mul (hA i j)
      (contMDiff_fieldDeriv_family hs (hW j))) (hW i)).add
    (contMDiff_finsetSum fun i _ => contMDiff_complex_mul (hB i)
      (contMDiff_fieldDeriv_family hs (hW i)))).add (contMDiff_complex_mul hc hs)

variable {A : ι → ι → X → ℂ} (hA : ∀ i j, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (A i j)) (B : ι → X → ℂ)
  (c : X → ℂ)

include hA

/-- The operator commutes with a smooth map that permutes the fields and the coefficients. -/
theorem secondOrderOperator_comp {Φ : X → X} (hΦ : ContMDiff (𝓡 n) (𝓡 n) ∞ Φ) (σ : Equiv.Perm ι)
    (hWΦ : ∀ i x, mfderiv (𝓡 n) (𝓡 n) Φ x (W i x) = W (σ i) (Φ x))
    (hAΦ : ∀ i j x, A (σ i) (σ j) (Φ x) = A i j x) (hBΦ : ∀ i x, B (σ i) (Φ x) = B i x)
    (hcΦ : ∀ x, c (Φ x) = c x) {s : X → ℂ} (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ s) (x : X) :
    secondOrderOperator W A B c (fun y => s (Φ y)) x = secondOrderOperator W A B c s (Φ x) := by
  have h1 : ∀ {f : X → ℂ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f → ∀ i y,
      fieldDeriv (W i) (fun y => f (Φ y)) y = fieldDeriv (W (σ i)) f (Φ y) := fun hf i y =>
    fieldDeriv_comp (hf.mdifferentiableAt (by simp)) (hΦ.mdifferentiableAt (by simp)) (hWΦ i y)
  have h2 : ∀ i y, ∑ j, A i j y * fieldDeriv (W j) (fun y => s (Φ y)) y =
      ∑ j, A (σ i) j (Φ y) * fieldDeriv (W j) s (Φ y) := fun i y => by
    rw [← Equiv.sum_comp σ fun j => A (σ i) j (Φ y) * fieldDeriv (W j) s (Φ y)]
    exact Finset.sum_congr rfl fun j _ => by rw [h1 hs, hAΦ]
  have h3 : ∀ i, fieldDeriv (W i)
      (fun y => ∑ j, A i j y * fieldDeriv (W j) (fun y => s (Φ y)) y) x =
      fieldDeriv (W (σ i)) (fun y => ∑ j, A (σ i) j y * fieldDeriv (W j) s y) (Φ x) := fun i => by
    rw [funext (h2 i)]
    exact h1 (contMDiff_finsetSum fun j _ => contMDiff_complex_mul (hA _ j)
      (contMDiff_fieldDeriv hs (hW j))) i x
  have h4 := Equiv.sum_comp σ fun i =>
    fieldDeriv (W i) (fun y => ∑ j, A i j y * fieldDeriv (W j) s y) (Φ x)
  have h5 := Equiv.sum_comp σ fun i => B i (Φ x) * fieldDeriv (W i) s (Φ x)
  rw [secondOrderOperator, secondOrderOperator, Finset.sum_congr rfl fun i _ => h3 i, h4, ← h5, hcΦ]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [h1 hs, hBΦ]

/-- The operator is additive on smooth functions. -/
theorem secondOrderOperator_add {s s' : X → ℂ} (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ s)
    (hs' : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ s') (x : X) :
    secondOrderOperator W A B c (fun y => s y + s' y) x =
      secondOrderOperator W A B c s x + secondOrderOperator W A B c s' x := by
  have h1 : ∀ i y, fieldDeriv (W i) (fun y => s y + s' y) y =
      fieldDeriv (W i) s y + fieldDeriv (W i) s' y := fun i y =>
    fieldDeriv_add (W i) (hs.mdifferentiableAt (by simp)) (hs'.mdifferentiableAt (by simp))
  have h2 : ∀ {f : X → ℂ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f → ∀ i,
      ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ fun y => ∑ j, A i j y * fieldDeriv (W j) f y := fun hf i =>
    contMDiff_finsetSum fun j _ => contMDiff_complex_mul (hA i j) (contMDiff_fieldDeriv hf (hW j))
  have h3 : ∀ i, fieldDeriv (W i)
      (fun y => ∑ j, A i j y * fieldDeriv (W j) (fun y => s y + s' y) y) x =
      fieldDeriv (W i) (fun y => ∑ j, A i j y * fieldDeriv (W j) s y) x +
        fieldDeriv (W i) (fun y => ∑ j, A i j y * fieldDeriv (W j) s' y) x := fun i => by
    rw [← fieldDeriv_add (W i) ((h2 hs i).mdifferentiableAt (by simp))
      ((h2 hs' i).mdifferentiableAt (by simp))]
    simp only [h1, mul_add, Finset.sum_add_distrib]
  simp only [secondOrderOperator]
  rw [Finset.sum_congr rfl fun i _ => h3 i]
  simp only [h1, mul_add, Finset.sum_add_distrib]
  ring

/-- The value of the operator on the product with a function that vanishes at a point together
with its derivatives along the fields. -/
theorem secondOrderOperator_mul_of_zero {F s : X → ℂ} (hF : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ F)
    (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ s) {x : X} (h0 : F x = 0)
    (h1 : ∀ i, fieldDeriv (W i) F x = 0) :
    secondOrderOperator W A B c (fun y => F y * s y) x =
      (∑ i, ∑ j, A i j x * fieldDeriv (W i) (fieldDeriv (W j) F) x) * s x := by
  have hWs : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (fieldDeriv (W i) s) := fun i =>
    contMDiff_fieldDeriv hs (hW i)
  have hWF : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (fieldDeriv (W i) F) := fun i =>
    contMDiff_fieldDeriv hF (hW i)
  have h2 : ∀ i y, fieldDeriv (W i) (fun y => F y * s y) y =
      F y * fieldDeriv (W i) s y + fieldDeriv (W i) F y * s y := fun i y =>
    fieldDeriv_mul (W i) (hF.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  have h3 : ∀ i y, ∑ j, A i j y * fieldDeriv (W j) (fun y => F y * s y) y =
      F y * (∑ j, A i j y * fieldDeriv (W j) s y) +
        (∑ j, A i j y * fieldDeriv (W j) F y) * s y := fun i y => by
    simp only [h2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h4 : ∀ {f : X → ℂ}, (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (fieldDeriv (W j) f)) → ∀ i,
      ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ fun y => ∑ j, A i j y * fieldDeriv (W j) f y := fun hf i =>
    contMDiff_finsetSum fun j _ => contMDiff_complex_mul (hA i j) (hf j)
  have h5 : ∀ i, fieldDeriv (W i)
      (fun y => ∑ j, A i j y * fieldDeriv (W j) (fun y => F y * s y) y) x =
      (∑ j, A i j x * fieldDeriv (W i) (fieldDeriv (W j) F) x) * s x := fun i => by
    have e1 := fieldDeriv_add (W i)
      ((contMDiff_complex_mul hF (h4 hWs i)).mdifferentiableAt (by simp) (x := x))
      ((contMDiff_complex_mul (h4 hWF i) hs).mdifferentiableAt (by simp))
    rw [funext (h3 i), e1, fieldDeriv_mul (W i) (hF.mdifferentiableAt (by simp))
      ((h4 hWs i).mdifferentiableAt (by simp)), fieldDeriv_mul (W i)
      ((h4 hWF i).mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)), h0, h1 i,
      fieldDeriv_sum (W i) _ fun j =>
        (contMDiff_complex_mul (hA i j) (hWF j)).mdifferentiableAt (by simp)]
    simp only [h1, mul_zero, Finset.sum_const_zero, zero_mul, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fieldDeriv_mul (W i) ((hA i j).mdifferentiableAt (by simp))
      ((hWF j).mdifferentiableAt (by simp)), h1 j, mul_zero, add_zero]
  rw [secondOrderOperator, Finset.sum_congr rfl fun i _ => h5 i, ← Finset.sum_mul]
  simp only [h2, h0, h1, zero_mul, mul_zero, add_zero, Finset.sum_const_zero]

/-- The operator is homogeneous on smooth functions. -/
theorem secondOrderOperator_smul (a : ℂ) {s : X → ℂ} (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ s) (x : X) :
    secondOrderOperator W A B c (fun y => a * s y) x = a * secondOrderOperator W A B c s x := by
  have h0 : ∀ {f : X → ℂ} i y, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f →
      fieldDeriv (W i) (fun y => a * f y) y = a * fieldDeriv (W i) f y := fun i y hf => by
    rw [fieldDeriv_mul (W i) mdifferentiableAt_const (hf.mdifferentiableAt (by simp)),
      fieldDeriv_const, zero_mul, add_zero]
  have h2 : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ fun y => ∑ j, A i j y * fieldDeriv (W j) s y :=
    fun i => contMDiff_finsetSum fun j _ => contMDiff_complex_mul (hA i j)
      (contMDiff_fieldDeriv hs (hW j))
  have h3 : ∀ i y, ∑ j, A i j y * fieldDeriv (W j) (fun y => a * s y) y =
      a * ∑ j, A i j y * fieldDeriv (W j) s y := fun i y => by
    simp only [h0 _ _ hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h4 : ∀ i, fieldDeriv (W i)
      (fun y => ∑ j, A i j y * fieldDeriv (W j) (fun y => a * s y) y) x =
      a * fieldDeriv (W i) (fun y => ∑ j, A i j y * fieldDeriv (W j) s y) x := fun i => by
    rw [funext (h3 i), h0 i x (h2 i)]
  simp only [secondOrderOperator]
  rw [Finset.sum_congr rfl fun i _ => h4 i]
  simp only [h0 _ _ hs, mul_left_comm _ a, ← Finset.mul_sum, ← mul_add]

end FurtherTheory.Faithful

end
