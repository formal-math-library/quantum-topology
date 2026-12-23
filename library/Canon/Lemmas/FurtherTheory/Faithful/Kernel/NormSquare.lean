/-
Second order operators of type (2, 0) on the square of the norm of a holomorphic section.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Kernel.FieldDerivative
import Canon.Lemmas.FurtherTheory.Faithful.Kernel.OperatorBound

/-!
# The square of the norm of a holomorphic section

Let `D s = ∑ W_i (a_ij W_j s) + ∑ b_i W_i s` be a second order operator on the complex functions of
a manifold, with real vector fields `W_i` and complex coefficients for which the conjugate
derivatives `∑ conj a_ij W_j s`, `∑ conj a_ij W_i s` and `∑ conj b_i W_i s` of a function `s`
vanish.  Then the product of `D s` and the conjugate of `s` is `D` applied to the square `|s|²`.

## Main result

* `FurtherTheory.Faithful.re_conj_mul_eq_fieldOperators`: the real part of this identity.
-/

open Bundle Manifold Set
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherTheory.Faithful

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

/-- The square of the norm of a smooth complex function is smooth. -/
theorem contMDiff_normSq {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace H Y] {f : Y → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y => Complex.normSq (f y) := by
  have h := Complex.reCLM.contDiff.contMDiff.comp
    (contMDiff_complex_mul (Complex.conjCLE.contDiff.contMDiff.comp hf) hf)
  refine h.congr fun y => ?_
  show Complex.normSq (f y) = (conj (f y) * f y).re
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

variable [IsManifold (𝓡 n) ∞ X] {ι : Type*} [Fintype ι] {W : ι → Π x : X, TangentSpace (𝓡 n) x}

/-- **The square of the norm of a holomorphic section**: for an operator of type `(2, 0)` the
product of `D s` with the conjugate of `s` has the same real part as `D |s|²`. -/
theorem re_conj_mul_eq_fieldOperators
    (hW : ∀ i, ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, W i x⟩ : TangentBundle (𝓡 n) X))
    {A : ι → ι → ℝ × X → ℂ} (hA : ∀ i j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℂ) ∞ (A i j))
    (B : ι → ℝ × X → ℂ) (t : ℝ) {s : X → ℂ} (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ s)
    (h₁ : ∀ i x, ∑ j, conj (A i j (t, x)) * fieldDeriv (W j) s x = 0)
    (h₂ : ∀ j x, ∑ i, conj (A i j (t, x)) * fieldDeriv (W i) s x = 0)
    (h₃ : ∀ x, ∑ i, conj (B i (t, x)) * fieldDeriv (W i) s x = 0) (x : X) :
    (conj (s x) * (∑ i, fieldDeriv (W i) (fun y => ∑ j, A i j (t, y) * fieldDeriv (W j) s y) x +
        ∑ i, B i (t, x) * fieldDeriv (W i) s x)).re =
      fieldOperators W (fun i j q => (A i j q).re) (fun i q => (B i q).re) t
        (fun y => Complex.normSq (s y)) x := by
  have hcs : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ fun y => conj (s y) :=
    Complex.conjCLE.contDiff.contMDiff.comp hs
  have hWs : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (fieldDeriv (W i) s) := fun i =>
    contMDiff_fieldDeriv hs (hW i)
  have hAt : ∀ i j, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ fun y => A i j (t, y) := fun i j =>
    (hA i j).comp (contMDiff_const.prodMk contMDiff_id)
  have hZ : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ fun y => ∑ j, A i j (t, y) * fieldDeriv (W j) s y :=
    fun i => contMDiff_finsetSum fun j _ => contMDiff_complex_mul (hAt i j) (hWs j)
  have hconj : ∀ i y, fieldDeriv (W i) (fun y => conj (s y)) y = conj (fieldDeriv (W i) s y) :=
    fun i y => fieldDeriv_clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) (W i)
      (hs.mdifferentiableAt (by simp))
  have hns := contMDiff_normSq hs
  have hρ : ∀ i y, ((fieldDeriv (W i) (fun y => Complex.normSq (s y)) y : ℝ) : ℂ) =
      conj (s y) * fieldDeriv (W i) s y + conj (fieldDeriv (W i) s y) * s y := fun i y => by
    have h := fieldDeriv_clm_comp Complex.ofRealCLM (W i) (hns.mdifferentiableAt (by simp) (x := y))
    rw [← hconj, ← fieldDeriv_mul (W i) (hcs.mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))]
    refine h.symm.trans (congrArg (fun f => fieldDeriv (W i) f y) (funext fun z => ?_))
    exact Complex.normSq_eq_conj_mul_self
  have hG : ∀ i y, ∑ j, A i j (t, y) * (fieldDeriv (W j) (fun y => Complex.normSq (s y)) y : ℝ) =
      conj (s y) * ∑ j, A i j (t, y) * fieldDeriv (W j) s y := fun i y => by
    have h := congrArg (fun z => s y * conj z) (h₁ i y)
    simp only [map_sum, map_mul, Complex.conj_conj, Finset.mul_sum, map_zero, mul_zero] at h
    rw [Finset.mul_sum, ← add_zero (∑ j, conj (s y) * _), ← h, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hρ]; ring
  have hWG : ∀ i, fieldDeriv (W i)
      (fun y => ∑ j, A i j (t, y) * (fieldDeriv (W j) (fun y => Complex.normSq (s y)) y : ℝ)) x =
      conj (s x) * fieldDeriv (W i) (fun y => ∑ j, A i j (t, y) * fieldDeriv (W j) s y) x +
        conj (fieldDeriv (W i) s x) * ∑ j, A i j (t, x) * fieldDeriv (W j) s x := fun i => by
    rw [← hconj, ← fieldDeriv_mul (W i) (hcs.mdifferentiableAt (by simp))
      ((hZ i).mdifferentiableAt (by simp)), funext (hG i)]
  have h0 : ∑ i, conj (fieldDeriv (W i) s x) * ∑ j, A i j (t, x) * fieldDeriv (W j) s x = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h := congrArg (fun z => fieldDeriv (W j) s x * conj z) (h₂ j x)
    simp only [map_sum, map_mul, Complex.conj_conj, Finset.mul_sum, map_zero, mul_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hB : ∑ i, B i (t, x) * (fieldDeriv (W i) (fun y => Complex.normSq (s y)) x : ℝ) =
      conj (s x) * ∑ i, B i (t, x) * fieldDeriv (W i) s x := by
    have h := congrArg (fun z => s x * conj z) (h₃ x)
    simp only [map_sum, map_mul, Complex.conj_conj, Finset.mul_sum, map_zero, mul_zero] at h
    rw [Finset.mul_sum, ← add_zero (∑ i, conj (s x) * _), ← h, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hρ]; ring
  have hGs : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ fun y => ∑ j, A i j (t, y) *
      (fieldDeriv (W j) (fun y => Complex.normSq (s y)) y : ℝ) := fun i =>
    (contMDiff_complex_mul hcs (hZ i)).congr (hG i)
  have hre : ∀ i, fieldDeriv (W i) (fun y => ∑ j, (A i j (t, y)).re *
      fieldDeriv (W j) (fun y => Complex.normSq (s y)) y) x = (fieldDeriv (W i) (fun y => ∑ j,
        A i j (t, y) * (fieldDeriv (W j) (fun y => Complex.normSq (s y)) y : ℝ)) x).re :=
      fun i => by
    refine Eq.trans ?_ (fieldDeriv_clm_comp Complex.reCLM (W i)
      ((hGs i).mdifferentiableAt (by simp)))
    simp
  rw [mul_add, ← hB, Complex.add_re, fieldOperators]
  congr 1
  · rw [Finset.sum_congr rfl fun i _ => (hre i).trans (congrArg Complex.re (hWG i)),
      ← Complex.re_sum, Finset.sum_add_distrib, h0, add_zero, Finset.mul_sum]
  · simp

end FurtherTheory.Faithful

end
