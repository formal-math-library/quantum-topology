/-
The curvature of the four-sphere and of the projective plane as matrices with integer entries.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Values

/-!
# The curvature of the four-sphere and of the projective plane

The Riemannian curvature of the four-sphere and that of the complex projective plane have integer
coefficients in the frames of the symmetric space.  The curvature terms in the formulas of
Weitzenböck for the operator `(d*, d⁺)` and its adjoint are products of such matrices.  The
orientation of the projective plane is the one for which the Kähler form is anti-self-dual.

## Main definitions

* `FurtherProofs.InstantonKnot.kaehlerMatrix`: the Kähler form.
* `FurtherProofs.InstantonKnot.symmetricCurvature κ`: the curvature, for `κ = 0` that of the
  sphere, for the Kähler form that of the projective plane.

## Main results

* `FurtherProofs.InstantonKnot.sum_inner_valueSymbol_nonpos`,
  `FurtherProofs.InstantonKnot.sum_inner_adjoint_valueSymbol_nonpos`: the signs of the terms.
-/

open scoped RealInnerProductSpace Matrix

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The matrices of the symbol of the operator `(d*, d⁺)`, with integer entries. -/
private def intSymbol : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![1, !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0],
    !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0],
    !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0]]

/-- The Kähler form of the projective plane in a frame of the opposite orientation. -/
def kaehlerMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

/-- The Riemannian curvature of a symmetric space with the Kähler form `κ`. -/
def symmetricCurvature (κ : Matrix (Fin 4) (Fin 4) ℤ) (i j : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun m l => (1 : Matrix (Fin 4) (Fin 4) ℤ) j l * (1 : Matrix (Fin 4) (Fin 4) ℤ) m i -
    (1 : Matrix (Fin 4) (Fin 4) ℤ) i l * (1 : Matrix (Fin 4) (Fin 4) ℤ) m j -
    κ j l * κ m i + κ i l * κ m j - 2 * κ j i * κ m l

/-- The curvature on the values of the operator. -/
private def valueCurvature (κ : Matrix (Fin 4) (Fin 4) ℤ) (i j : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  symmetricCurvature κ i j + ∑ m, symmetricCurvature κ i j m 0 • intSymbol m

private theorem map_intSymbol (k : Fin 4) :
    (intSymbol k).map (Int.cast : ℤ → ℝ) = symbolMatrix k := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [intSymbol, symbolMatrix]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem sum_inner_sum_smul (A B : Matrix (Fin 4) (Fin 4) ℤ) (a b : Fin 4 → V) :
    ∑ i, ⟪∑ p, (A i p : ℝ) • a p, ∑ q, (B i q : ℝ) • b q⟫ =
      ∑ p, ∑ q, ((Aᵀ * B) p q : ℤ) * ⟪a p, b q⟫ := by
  have h (i : Fin 4) : ⟪∑ p, (A i p : ℝ) • a p, ∑ q, (B i q : ℝ) • b q⟫ =
      ∑ p, ∑ q, (A i p * B i q : ℝ) * ⟪a p, b q⟫ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun q _ => by
      rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  simp only [h, Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_comm

/-- The curvature term as a sum over products of matrices. -/
private theorem sum_inner_eq {S : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ}
    {γ : Fin 4 → (PiLp 2 fun _ : Fin 4 => V) →L[ℝ] PiLp 2 fun _ : Fin 4 => V}
    (hγ : ∀ k a i, γ k a i = ∑ j, (S k i j : ℝ) • a j)
    {R : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℤ} {κ : Matrix (Fin 4) (Fin 4) ℤ} {J : V →L[ℝ] V}
    {K : Fin 4 → Fin 4 → (PiLp 2 fun _ : Fin 4 => V) →L[ℝ] PiLp 2 fun _ : Fin 4 => V}
    (hK : ∀ i j a m, K i j a m = (κ i j : ℝ) • J (a m) + ∑ l, (R i j m l : ℝ) • a l)
    (a : PiLp 2 fun _ : Fin 4 => V) : ∑ j, ∑ i, ⟪γ j a, γ i (K j i a)⟫ =
      ∑ p, ∑ q, (((∑ j, ∑ i, (S j)ᵀ * S i * R j i) p q : ℤ) * ⟪a p, a q⟫ +
        ((∑ j, ∑ i, κ j i • ((S j)ᵀ * S i)) p q : ℤ) * ⟪a p, J (a q)⟫) := by
  have h1 (j i : Fin 4) : ⟪γ j a, γ i (K j i a)⟫ =
      ∑ p, ∑ q, ((((S j)ᵀ * S i * R j i) p q : ℤ) * ⟪a p, a q⟫ +
        ((κ j i • ((S j)ᵀ * S i)) p q : ℤ) * ⟪a p, J (a q)⟫) := by
    rw [PiLp.inner_apply]
    simp only [hγ, hK]
    rw [sum_inner_sum_smul (S j) (S i) a fun m =>
      (κ j i : ℝ) • J (a m) + ∑ l, (R j i m l : ℝ) • a l]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [inner_add_right, inner_sum, real_inner_smul_right, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, Matrix.mul_apply (N := R j i), Int.cast_sum, Int.cast_mul, Finset.sum_mul,
      Matrix.smul_apply, smul_eq_mul, mul_assoc]
    rw [add_comm, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun q _ => ?_)
    ring
  simp only [h1, Matrix.sum_apply, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]

private theorem valueSymbol_apply_eq (k : Fin 4) (a : PiLp 2 fun _ : Fin 4 => V) (i : Fin 4) :
    valueSymbol V k a i = ∑ j, (intSymbol k i j : ℝ) • a j := by
  rw [valueSymbol_apply, ← map_intSymbol]
  rfl

private theorem two_mul_le {J : V →L[ℝ] V} (hJ : ∀ v, ‖J v‖ ≤ 2 * ‖v‖) (v w : V) :
    |⟪v, J w⟫| ≤ ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  have h1 := (abs_real_inner_le_norm v (J w)).trans
    (mul_le_mul_of_nonneg_left (hJ w) (norm_nonneg v))
  nlinarith [sq_nonneg (‖v‖ - ‖w‖)]

variable {κ : Matrix (Fin 4) (Fin 4) ℤ} (hκ : κ = 0 ∨ κ = kaehlerMatrix) {J : V →L[ℝ] V}
  {K K' : Fin 4 → Fin 4 → (PiLp 2 fun _ : Fin 4 => V) →L[ℝ] PiLp 2 fun _ : Fin 4 => V}
  (hK : ∀ i j a m, K i j a m =
    (κ i j : ℝ) • J (a m) + ∑ l, (symmetricCurvature κ i j m l : ℝ) • a l)
include hκ hK

/-- **The curvature term of the operator is not negative.** -/
theorem sum_inner_valueSymbol_nonpos (hJ : ∀ v, ‖J v‖ ≤ 2 * ‖v‖)
    (a : PiLp 2 fun _ : Fin 4 => V) :
    ∑ j, ∑ i, ⟪valueSymbol V j a, valueSymbol V i (K j i a)⟫ ≤ 0 := by
  rw [sum_inner_eq valueSymbol_apply_eq hK]
  obtain rfl | rfl := hκ
  · have h1 : ∑ j, ∑ i, (intSymbol j)ᵀ * intSymbol i * symmetricCurvature 0 j i = (-6 : ℤ) • 1 := by
      decide +kernel
    have h2 : ∑ j, ∑ i, (0 : Matrix (Fin 4) (Fin 4) ℤ) j i • ((intSymbol j)ᵀ * intSymbol i) =
        0 := by
      simp
    rw [h1, h2]
    simp only [Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply]
    simp
    nlinarith [sq_nonneg ‖a 0‖, sq_nonneg ‖a 1‖, sq_nonneg ‖a 2‖, sq_nonneg ‖a 3‖]
  · have h1 : ∑ j, ∑ i, (intSymbol j)ᵀ * intSymbol i * symmetricCurvature kaehlerMatrix j i =
        (-12 : ℤ) • 1 := by decide +kernel
    have h2 : ∑ j, ∑ i, kaehlerMatrix j i • ((intSymbol j)ᵀ * intSymbol i) =
        (4 : ℤ) • kaehlerMatrix := by decide +kernel
    have h3 := abs_le.1 (two_mul_le hJ (a 0) (a 1))
    have h4 := abs_le.1 (two_mul_le hJ (a 1) (a 0))
    have h5 := abs_le.1 (two_mul_le hJ (a 2) (a 3))
    have h6 := abs_le.1 (two_mul_le hJ (a 3) (a 2))
    rw [h1, h2]
    simp only [Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply]
    simp [kaehlerMatrix]
    nlinarith [sq_nonneg ‖a 0‖, sq_nonneg ‖a 1‖, sq_nonneg ‖a 2‖, sq_nonneg ‖a 3‖]

/-- A form on which the curvature vanishes is zero. -/
theorem eq_zero_of_forall_curvature {a : PiLp 2 fun _ : Fin 4 => V} (h : ∀ i j, K i j a = 0) :
    a = 0 := by
  have h1 (i j m : Fin 4) (hij : κ i j = 0) :
      ∑ l, (symmetricCurvature κ i j m l : ℝ) • a l = 0 := by
    have h2 := hK i j a m
    rw [h, hij] at h2
    simpa using h2.symm
  have h2 := h1 2 0 2
  have h3 := h1 2 1 2
  have h4 := h1 0 2 0
  have h5 := h1 0 3 0
  obtain rfl | rfl := hκ <;>
    simp [symmetricCurvature, kaehlerMatrix, Matrix.one_apply] at h2 h3 h4 h5 <;>
    ext i : 1 <;> fin_cases i <;> assumption

variable (hK' : ∀ i j a, K' i j a =
  K i j a + ∑ m, (symmetricCurvature κ i j m 0 : ℝ) • valueSymbol V m a)
include hK'

omit hκ in
private theorem valueCurvature_apply (i j : Fin 4) (a : PiLp 2 fun _ : Fin 4 => V) (m : Fin 4) :
    K' i j a m = (κ i j : ℝ) • J (a m) + ∑ l, (valueCurvature κ i j m l : ℝ) • a l := by
  rw [hK', PiLp.add_apply, hK, add_assoc, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, valueSymbol_apply_eq, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_smul, ← add_smul, valueCurvature, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_sum, Int.cast_mul]

/-- **The curvature term of the adjoint operator is positive on self-dual forms.** -/
theorem sum_inner_adjoint_valueSymbol_le [FiniteDimensional ℝ V]
    (a : PiLp 2 fun _ : Fin 4 => V) :
    ∑ j, ∑ i, ⟪(-ContinuousLinearMap.adjoint (valueSymbol V j)) a,
      (-ContinuousLinearMap.adjoint (valueSymbol V i)) (K' j i a)⟫ ≤
        -8 * ∑ m : Fin 3, ‖a m.succ‖ ^ 2 := by
  have hγ (k : Fin 4) (a : PiLp 2 fun _ : Fin 4 => V) (i : Fin 4) :
      (-ContinuousLinearMap.adjoint (valueSymbol V k)) a i =
        ∑ j, ((-(intSymbol k)ᵀ : Matrix (Fin 4) (Fin 4) ℤ) i j : ℝ) • a j := by
    have h1 : ContinuousLinearMap.adjoint (valueSymbol V k) a i = ∑ j, symbolMatrix k j i • a j :=
      congrArg (fun f : (PiLp 2 fun _ : Fin 4 => V) →L[ℝ] PiLp 2 fun _ : Fin 4 => V => f a i)
        (rotateForm (V := V) (symbolMatrix k) (symbolMatrix_mul_transpose k)).adjoint_eq_symm
    rw [_root_.neg_apply, PiLp.neg_apply, h1, ← Finset.sum_neg_distrib, ← map_intSymbol]
    exact Finset.sum_congr rfl fun j _ => by simp
  rw [sum_inner_eq hγ (valueCurvature_apply hK hK')]
  obtain rfl | rfl := hκ
  · have h1 : ∑ j, ∑ i, (-(intSymbol j)ᵀ)ᵀ * -(intSymbol i)ᵀ * valueCurvature 0 j i =
        !![0, 0, 0, 0; 0, -8, 0, 0; 0, 0, -8, 0; 0, 0, 0, -8] := by decide +kernel
    have h2 : ∑ j, ∑ i, (0 : Matrix (Fin 4) (Fin 4) ℤ) j i •
        ((-(intSymbol j)ᵀ)ᵀ * -(intSymbol i)ᵀ) = 0 := by simp
    rw [h1, h2]
    simp [Fin.sum_univ_four, Fin.sum_univ_three]
    nlinarith [sq_nonneg ‖a 1‖, sq_nonneg ‖a 2‖, sq_nonneg ‖a 3‖]
  · have h1 : ∑ j, ∑ i, (-(intSymbol j)ᵀ)ᵀ * -(intSymbol i)ᵀ * valueCurvature kaehlerMatrix j i =
        !![0, 0, 0, 0; 0, -16, 0, 0; 0, 0, -16, 0; 0, 0, 0, -16] := by decide +kernel
    have h2 : ∑ j, ∑ i, kaehlerMatrix j i • ((-(intSymbol j)ᵀ)ᵀ * -(intSymbol i)ᵀ) = 0 := by
      decide +kernel
    rw [h1, h2]
    simp [Fin.sum_univ_four, Fin.sum_univ_three]
    nlinarith [sq_nonneg ‖a 1‖, sq_nonneg ‖a 2‖, sq_nonneg ‖a 3‖]

/-- **The curvature term of the adjoint operator is not negative.** -/
theorem sum_inner_adjoint_valueSymbol_nonpos [FiniteDimensional ℝ V]
    (a : PiLp 2 fun _ : Fin 4 => V) :
    ∑ j, ∑ i, ⟪(-ContinuousLinearMap.adjoint (valueSymbol V j)) a,
      (-ContinuousLinearMap.adjoint (valueSymbol V i)) (K' j i a)⟫ ≤ 0 :=
  (sum_inner_adjoint_valueSymbol_le hκ hK hK' a).trans
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The self-dual part of a value on which the curvature vanishes is zero. -/
theorem eq_zero_of_forall_valueCurvature {a : PiLp 2 fun _ : Fin 4 => V}
    (h : ∀ i j, K' i j a = 0) (m : Fin 4) (hm : m ≠ 0) : a m = 0 := by
  have h1 (i j m : Fin 4) (hij : κ i j = 0) :
      ∑ l, (valueCurvature κ i j m l : ℝ) • a l = 0 := by
    have h2 := valueCurvature_apply hK hK' i j a m
    rw [h, hij] at h2
    simpa using h2.symm
  obtain rfl | rfl := hκ
  · have h2 : valueCurvature 0 0 2 = !![0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0; 0, 1, 0, 0] := by
      decide +kernel
    have h3 : valueCurvature 0 0 3 = !![0, 0, 0, 0; 0, 0, 1, 0; 0, -1, 0, 0; 0, 0, 0, 0] := by
      decide +kernel
    have h4 := h1 0 2 1 rfl
    have h5 := h1 0 2 3 rfl
    have h6 := h1 0 3 1 rfl
    rw [h2] at h4 h5
    rw [h3] at h6
    fin_cases m <;> simp_all [Fin.sum_univ_four]
  · have h2 : valueCurvature kaehlerMatrix 0 2 =
        !![0, 0, 0, 0; 0, 0, 0, -2; 0, 0, 0, 0; 0, 2, 0, 0] := by decide +kernel
    have h3 : valueCurvature kaehlerMatrix 0 3 =
        !![0, 0, 0, 0; 0, 0, 2, 0; 0, -2, 0, 0; 0, 0, 0, 0] := by decide +kernel
    have h4 := h1 0 2 1 rfl
    have h5 := h1 0 2 3 rfl
    have h6 := h1 0 3 1 rfl
    rw [h2] at h4 h5
    rw [h3] at h6
    fin_cases m <;> simp_all [Fin.sum_univ_four]

end FurtherProofs.InstantonKnot
