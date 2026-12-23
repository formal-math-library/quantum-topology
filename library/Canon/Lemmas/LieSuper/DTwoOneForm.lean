import Canon.Lemmas.LieSuper.DTwoOne
import Canon.LieSuper.Metrized

/-!
# The invariant form of `D(2,1;α)`

The Lie superalgebra `LieSuperalgebraB.dTwoOne σ₁ σ₂ σ₃` on
`sl(2) × sl(2) × sl(2) × (k² ⊗ k² ⊗ k²)` is metrized over a field in which `2` is invertible when
none of the three parameters vanishes.

* `LieSuperalgebraB.tensorPairing`: the pairing `ω ⊗ ω ⊗ ω` of two tensors by the symplectic form
  of the plane in each of the three indices.
* `LieSuperalgebraB.trace_mul_pairFirst`, `LieSuperalgebraB.tensorPairing_actFirst`: the trace of a
  traceless matrix against the `sl(2)`-valued pairing of two tensors is `-2` times the pairing of
  the tensors with the matrix acting on the first, and the pairing is invariant under the action
  of traceless matrices.
* `LieSuperalgebraB.dTwoOneForm`: the form `σ₂ σ₃ Tr(A A') + σ₁ σ₃ Tr(B B') + σ₁ σ₂ Tr(C C') -
  2 σ₁ σ₂ σ₃ (ω ⊗ ω ⊗ ω)(T, T')`.
* `LieSuperalgebraB.dTwoOne_isMetrized`: the form makes `dTwoOne σ₁ σ₂ σ₃` a metrized Lie
  superalgebra.
-/

namespace LieSuperalgebraB

open Matrix

/-! ### The pairing of tensors -/

section Pairing

variable {R : Type*} [CommRing R]

/-- The pairing `(ω ⊗ ω ⊗ ω)(T, U)` of two tensors by the symplectic form of the plane in each
of the three indices, written out. -/
def tensorPairing (T U : Tensor₃ R) : R :=
  T 0 0 0 * U 1 1 1 - T 0 0 1 * U 1 1 0 - T 0 1 0 * U 1 0 1 + T 0 1 1 * U 1 0 0 -
    T 1 0 0 * U 0 1 1 + T 1 0 1 * U 0 1 0 + T 1 1 0 * U 0 0 1 - T 1 1 1 * U 0 0 0

/-- The pairing `tensorPairing` is additive in its first argument. -/
theorem tensorPairing_add_left (T T' U : Tensor₃ R) :
    tensorPairing (T + T') U = tensorPairing T U + tensorPairing T' U := by
  simp only [tensorPairing, Pi.add_apply]
  ring

/-- The pairing `tensorPairing` of a difference of tensors with a tensor is the difference of the
pairings. -/
theorem tensorPairing_sub_left (T T' U : Tensor₃ R) :
    tensorPairing (T - T') U = tensorPairing T U - tensorPairing T' U := by
  simp only [tensorPairing, Pi.sub_apply]
  ring

/-- The pairing `tensorPairing` is additive in its second argument. -/
theorem tensorPairing_add_right (T U U' : Tensor₃ R) :
    tensorPairing T (U + U') = tensorPairing T U + tensorPairing T U' := by
  simp only [tensorPairing, Pi.add_apply]
  ring

/-- The pairing `tensorPairing` of a tensor with a difference of tensors is the difference of the
pairings. -/
theorem tensorPairing_sub_right (T U U' : Tensor₃ R) :
    tensorPairing T (U - U') = tensorPairing T U - tensorPairing T U' := by
  simp only [tensorPairing, Pi.sub_apply]
  ring

/-- A scalar factor of the first argument of `tensorPairing` comes out of the pairing. -/
theorem tensorPairing_smul_left (c : R) (T U : Tensor₃ R) :
    tensorPairing (c • T) U = c * tensorPairing T U := by
  simp only [tensorPairing, Pi.smul_apply, smul_eq_mul]
  ring

/-- A scalar factor of the second argument of `tensorPairing` comes out of the pairing. -/
theorem tensorPairing_smul_right (c : R) (T U : Tensor₃ R) :
    tensorPairing T (c • U) = c * tensorPairing T U := by
  simp only [tensorPairing, Pi.smul_apply, smul_eq_mul]
  ring

/-- The pairing `tensorPairing` of the zero tensor with any tensor is zero. -/
theorem tensorPairing_zero_left (U : Tensor₃ R) : tensorPairing (0 : Tensor₃ R) U = 0 := by
  simp [tensorPairing]

/-- The pairing `tensorPairing` of any tensor with the zero tensor is zero. -/
theorem tensorPairing_zero_right (T : Tensor₃ R) : tensorPairing T (0 : Tensor₃ R) = 0 := by
  simp [tensorPairing]

/-- The pairing of tensors is antisymmetric. -/
theorem tensorPairing_comm (T U : Tensor₃ R) : tensorPairing T U = -tensorPairing U T := by
  simp only [tensorPairing]
  ring

/-- Trace of a traceless matrix against the `sl(2)`-valued pairing of two tensors in the first
index. -/
theorem trace_mul_pairFirst {A : Matrix (Fin 2) (Fin 2) R} (hA : A 0 0 + A 1 1 = 0)
    (T U : Tensor₃ R) :
    (A * pairFirst T U).trace = -2 * tensorPairing (actFirst A T) U := by
  have h : A 1 1 = -A 0 0 := by linear_combination hA
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, pairFirst_apply_zero,
    pairFirst_apply_one, contractFirst_apply, tensorPairing, actFirst_apply, h]
  ring

/-- The pairing of tensors is invariant under traceless matrices acting on the first index. -/
theorem tensorPairing_actFirst {A : Matrix (Fin 2) (Fin 2) R} (hA : A 0 0 + A 1 1 = 0)
    (T U : Tensor₃ R) :
    tensorPairing (actFirst A T) U + tensorPairing T (actFirst A U) = 0 := by
  have h : A 1 1 = -A 0 0 := by linear_combination hA
  simp only [tensorPairing, actFirst_apply, h]
  ring

/-- Trace of a traceless matrix against the pairing of two tensors in the second index. -/
theorem trace_mul_pairFirst_swapLeft {A : Matrix (Fin 2) (Fin 2) R} (hA : A 0 0 + A 1 1 = 0)
    (T U : Tensor₃ R) :
    (A * pairFirst (swapLeft T) (swapLeft U)).trace =
      -2 * tensorPairing (swapLeft (actFirst A (swapLeft T))) U := by
  have h : A 1 1 = -A 0 0 := by linear_combination hA
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, pairFirst_apply_zero,
    pairFirst_apply_one, contractFirst_apply, tensorPairing, actFirst_apply, swapLeft, h]
  ring

/-- The pairing of tensors is invariant under traceless matrices acting on the second index. -/
theorem tensorPairing_actFirst_swapLeft {A : Matrix (Fin 2) (Fin 2) R} (hA : A 0 0 + A 1 1 = 0)
    (T U : Tensor₃ R) :
    tensorPairing (swapLeft (actFirst A (swapLeft T))) U +
      tensorPairing T (swapLeft (actFirst A (swapLeft U))) = 0 := by
  have h : A 1 1 = -A 0 0 := by linear_combination hA
  simp only [tensorPairing, actFirst_apply, swapLeft, h]
  ring

/-- Trace of a traceless matrix against the pairing of two tensors in the third index. -/
theorem trace_mul_pairFirst_swapOuter {A : Matrix (Fin 2) (Fin 2) R} (hA : A 0 0 + A 1 1 = 0)
    (T U : Tensor₃ R) :
    (A * pairFirst (swapOuter T) (swapOuter U)).trace =
      -2 * tensorPairing (swapOuter (actFirst A (swapOuter T))) U := by
  have h : A 1 1 = -A 0 0 := by linear_combination hA
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, pairFirst_apply_zero,
    pairFirst_apply_one, contractFirst_apply, tensorPairing, actFirst_apply, swapOuter, h]
  ring

/-- The pairing of tensors is invariant under traceless matrices acting on the third index. -/
theorem tensorPairing_actFirst_swapOuter {A : Matrix (Fin 2) (Fin 2) R} (hA : A 0 0 + A 1 1 = 0)
    (T U : Tensor₃ R) :
    tensorPairing (swapOuter (actFirst A (swapOuter T))) U +
      tensorPairing T (swapOuter (actFirst A (swapOuter U))) = 0 := by
  have h : A 1 1 = -A 0 0 := by linear_combination hA
  simp only [tensorPairing, actFirst_apply, swapOuter, h]
  ring

end Pairing

/-! ### The form -/

section Form

variable {R : Type*} [CommRing R]

/-- The bilinear form `σ₂ σ₃ Tr(A A') + σ₁ σ₃ Tr(B B') + σ₁ σ₂ Tr(C C') -
2 σ₁ σ₂ σ₃ (ω ⊗ ω ⊗ ω)(T, T')` on `gl(2) × gl(2) × gl(2) × (k² ⊗ k² ⊗ k²)`. -/
def dTwoOneAmbientForm (σ₁ σ₂ σ₃ : R) : LinearMap.BilinForm R (DTwoOneSpace R) :=
  LinearMap.mk₂ R
    (fun X Y => σ₂ * σ₃ * (X.1.1 * Y.1.1).trace + σ₁ * σ₃ * (X.1.2.1 * Y.1.2.1).trace +
      σ₁ * σ₂ * (X.1.2.2 * Y.1.2.2).trace - 2 * (σ₁ * σ₂ * σ₃) * tensorPairing X.2 Y.2)
    (fun X X' Y => by
      simp only [Prod.fst_add, Prod.snd_add, add_mul, Matrix.trace_add, tensorPairing_add_left]
      ring)
    (fun c X Y => by
      simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Matrix.trace_smul,
        tensorPairing_smul_left, smul_eq_mul]
      ring)
    (fun X Y Y' => by
      simp only [Prod.fst_add, Prod.snd_add, mul_add, Matrix.trace_add, tensorPairing_add_right]
      ring)
    (fun c X Y => by
      simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mul_smul, Matrix.trace_smul,
        tensorPairing_smul_right, smul_eq_mul]
      ring)

/-- The value of `dTwoOneAmbientForm σ₁ σ₂ σ₃` on the elements `(A, B, C, T)` and `(A', B', C', T')`
is `σ₂ σ₃ Tr(A A') + σ₁ σ₃ Tr(B B') + σ₁ σ₂ Tr(C C') - 2 σ₁ σ₂ σ₃ tensorPairing T T'`. -/
theorem dTwoOneAmbientForm_apply (σ₁ σ₂ σ₃ : R) (X Y : DTwoOneSpace R) :
    dTwoOneAmbientForm σ₁ σ₂ σ₃ X Y =
      σ₂ * σ₃ * (X.1.1 * Y.1.1).trace + σ₁ * σ₃ * (X.1.2.1 * Y.1.2.1).trace +
        σ₁ * σ₂ * (X.1.2.2 * Y.1.2.2).trace - 2 * (σ₁ * σ₂ * σ₃) * tensorPairing X.2 Y.2 :=
  rfl

/-- The form is invariant under the bracket on the elements whose matrices have trace zero. -/
theorem dTwoOneAmbientForm_bracket (σ₁ σ₂ σ₃ : R) {X Y Z : DTwoOneSpace R}
    (hX : X ∈ dTwoOneSubmodule R) (hY : Y ∈ dTwoOneSubmodule R) (hZ : Z ∈ dTwoOneSubmodule R) :
    dTwoOneAmbientForm σ₁ σ₂ σ₃ (dTwoOneBracket σ₁ σ₂ σ₃ X Y) Z =
      dTwoOneAmbientForm σ₁ σ₂ σ₃ X (dTwoOneBracket σ₁ σ₂ σ₃ Y Z) := by
  obtain ⟨⟨X₁, X₂, X₃⟩, XT⟩ := X
  obtain ⟨⟨Y₁, Y₂, Y₃⟩, YT⟩ := Y
  obtain ⟨⟨Z₁, Z₂, Z₃⟩, ZT⟩ := Z
  obtain ⟨hX1, hX2, hX3⟩ := mem_dTwoOneSubmodule.1 hX
  obtain ⟨hY1, hY2, hY3⟩ := mem_dTwoOneSubmodule.1 hY
  obtain ⟨hZ1, hZ2, hZ3⟩ := mem_dTwoOneSubmodule.1 hZ
  have tl : ∀ (A B C P : Matrix (Fin 2) (Fin 2) R) (s : R),
      ((A * B - B * A + s • P) * C).trace = (A * (B * C - C * B)).trace + s * (C * P).trace := by
    intro A B C P s
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have tr : ∀ (A B C P : Matrix (Fin 2) (Fin 2) R) (s : R),
      (A * (B * C - C * B + s • P)).trace = (A * (B * C - C * B)).trace + s * (A * P).trace := by
    intro A B C P s
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  simp only [dTwoOneAmbientForm_apply, dTwoOneBracket, tl, tr, tensorPairing_add_left,
    tensorPairing_sub_left, tensorPairing_add_right, tensorPairing_sub_right,
    trace_mul_pairFirst hZ1, trace_mul_pairFirst_swapLeft hZ2, trace_mul_pairFirst_swapOuter hZ3,
    trace_mul_pairFirst hX1, trace_mul_pairFirst_swapLeft hX2, trace_mul_pairFirst_swapOuter hX3]
  linear_combination (-2 * (σ₁ * σ₂ * σ₃)) * (tensorPairing_actFirst hZ1 XT YT +
    tensorPairing_actFirst_swapLeft hZ2 XT YT + tensorPairing_actFirst_swapOuter hZ3 XT YT -
    tensorPairing_actFirst hY1 XT ZT - tensorPairing_actFirst_swapLeft hY2 XT ZT -
    tensorPairing_actFirst_swapOuter hY3 XT ZT)

/-- The form on `sl(2) × sl(2) × sl(2) × (k² ⊗ k² ⊗ k²)`. -/
def dTwoOneForm (σ₁ σ₂ σ₃ : R) : LinearMap.BilinForm R (dTwoOneSubmodule R) :=
  (dTwoOneAmbientForm σ₁ σ₂ σ₃).restrict (dTwoOneSubmodule R)

/-- The form `dTwoOneForm σ₁ σ₂ σ₃` takes on two elements of `dTwoOneSubmodule R` the value of
`dTwoOneAmbientForm σ₁ σ₂ σ₃` on them. -/
theorem dTwoOneForm_apply (σ₁ σ₂ σ₃ : R) (x y : dTwoOneSubmodule R) :
    dTwoOneForm σ₁ σ₂ σ₃ x y = dTwoOneAmbientForm σ₁ σ₂ σ₃ x y :=
  rfl

/-- The form is invariant. -/
theorem dTwoOne_isInvariantForm (σ₁ σ₂ σ₃ : R) (hσ : σ₁ + σ₂ + σ₃ = 0) :
    (dTwoOne σ₁ σ₂ σ₃ hσ).IsInvariantForm (dTwoOneForm σ₁ σ₂ σ₃) :=
  fun x y z => dTwoOneAmbientForm_bracket σ₁ σ₂ σ₃ x.2 y.2 z.2

/-- The even and the odd part are orthogonal. -/
theorem dTwoOne_isEvenForm (σ₁ σ₂ σ₃ : R) (hσ : σ₁ + σ₂ + σ₃ = 0) :
    (dTwoOne σ₁ σ₂ σ₃ hσ).IsEvenForm (dTwoOneForm σ₁ σ₂ σ₃) := by
  intro x hx y hy
  have hx' : (x : DTwoOneSpace R).2 = 0 := mem_dTwoOnePart_zero.1 hx
  have hy' : (y : DTwoOneSpace R).1 = 0 := mem_dTwoOnePart_one.1 hy
  simp [dTwoOneForm_apply, dTwoOneAmbientForm_apply, hx', hy', tensorPairing_zero_left,
    tensorPairing_zero_right]

/-- The form is symmetric on the even part and antisymmetric on the odd part. -/
theorem dTwoOne_isSupersymmetricForm (σ₁ σ₂ σ₃ : R) (hσ : σ₁ + σ₂ + σ₃ = 0) :
    (dTwoOne σ₁ σ₂ σ₃ hσ).IsSupersymmetricForm (dTwoOneForm σ₁ σ₂ σ₃) := by
  intro i j x y hx hy
  have h1 : ∀ z : dTwoOneSubmodule R, z ∈ (dTwoOne σ₁ σ₂ σ₃ hσ).part 0 →
      (z : DTwoOneSpace R).2 = 0 := fun z hz => mem_dTwoOnePart_zero.1 hz
  have h2 : ∀ z : dTwoOneSubmodule R, z ∈ (dTwoOne σ₁ σ₂ σ₃ hσ).part 1 →
      (z : DTwoOneSpace R).1 = 0 := fun z hz => mem_dTwoOnePart_one.1 hz
  have hc : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  have v0 : (0 : ZMod 2).val = 0 := rfl
  have v1 : (1 : ZMod 2).val = 1 := rfl
  rw [dTwoOneForm_apply, dTwoOneForm_apply, dTwoOneAmbientForm_apply, dTwoOneAmbientForm_apply]
  rcases hc i with rfl | rfl <;> rcases hc j with rfl | rfl
  · have hx' := h1 x hx
    have hy' := h1 y hy
    simp [hx', hy', v0, tensorPairing_zero_left, Matrix.trace_mul_comm (y : DTwoOneSpace R).1.1,
      Matrix.trace_mul_comm (y : DTwoOneSpace R).1.2.1,
      Matrix.trace_mul_comm (y : DTwoOneSpace R).1.2.2]
  · have hx' := h1 x hx
    have hy' := h2 y hy
    simp [hx', hy', tensorPairing_zero_left, tensorPairing_zero_right]
  · have hx' := h2 x hx
    have hy' := h1 y hy
    simp [hx', hy', tensorPairing_zero_left, tensorPairing_zero_right]
  · have hx' := h2 x hx
    have hy' := h2 y hy
    simp [hx', hy', v1, tensorPairing_comm (y : DTwoOneSpace R).2]

end Form

/-! ### Non-degeneracy -/

section Nondegenerate

variable {F : Type*} [Field F]

/-- A traceless matrix of size two whose products with all traceless matrices have trace zero
vanishes, when `2` is invertible. -/
theorem eq_zero_of_trace_mul_eq_zero (h2 : (2 : F) ≠ 0) {M : Matrix (Fin 2) (Fin 2) F}
    (hM : M 0 0 + M 1 1 = 0)
    (h : ∀ A : Matrix (Fin 2) (Fin 2) F, A 0 0 + A 1 1 = 0 → (M * A).trace = 0) : M = 0 := by
  have he := h !![0, 1; 0, 0] (by simp)
  have hf := h !![0, 0; 1, 0] (by simp)
  have hh := h !![1, 0; 0, -1] (by simp)
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_zero, mul_one, zero_add, add_zero, mul_neg] at he hf hh
  have h00 : M 0 0 = 0 := by
    have : (2 : F) * M 0 0 = 0 := by linear_combination hM + hh
    exact (mul_eq_zero.1 this).resolve_left h2
  have h11 : M 1 1 = 0 := by linear_combination hM - h00
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact hf
  · exact he
  · exact h11

/-- A tensor whose pairings with all tensors vanish is zero. -/
theorem eq_zero_of_tensorPairing_eq_zero {T : Tensor₃ F}
    (h : ∀ U : Tensor₃ F, tensorPairing T U = 0) : T = 0 := by
  have h' : ∀ a b c : Fin 2, tensorPairing T (tensorUnit F a b c) = 0 :=
    fun a b c => h _
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k
  · simpa [tensorPairing, tensorUnit] using h' 1 1 1
  · simpa [tensorPairing, tensorUnit] using h' 1 1 0
  · simpa [tensorPairing, tensorUnit] using h' 1 0 1
  · simpa [tensorPairing, tensorUnit] using h' 1 0 0
  · simpa [tensorPairing, tensorUnit] using h' 0 1 1
  · simpa [tensorPairing, tensorUnit] using h' 0 1 0
  · simpa [tensorPairing, tensorUnit] using h' 0 0 1
  · simpa [tensorPairing, tensorUnit] using h' 0 0 0

/-- An element with traceless matrices vanishes when its matrices are orthogonal to all
traceless matrices for the trace form and its tensor to all tensors for the pairing. -/
theorem eq_zero_of_trace_of_tensorPairing (h2 : (2 : F) ≠ 0) {X : DTwoOneSpace F}
    (hX : X ∈ dTwoOneSubmodule F)
    (h₁ : ∀ A : Matrix (Fin 2) (Fin 2) F, A 0 0 + A 1 1 = 0 → (X.1.1 * A).trace = 0)
    (h₂ : ∀ A : Matrix (Fin 2) (Fin 2) F, A 0 0 + A 1 1 = 0 → (X.1.2.1 * A).trace = 0)
    (h₃ : ∀ A : Matrix (Fin 2) (Fin 2) F, A 0 0 + A 1 1 = 0 → (X.1.2.2 * A).trace = 0)
    (h₀ : ∀ U : Tensor₃ F, tensorPairing X.2 U = 0) : X = 0 := by
  obtain ⟨hX1, hX2, hX3⟩ := mem_dTwoOneSubmodule.1 hX
  exact Prod.ext (Prod.ext (eq_zero_of_trace_mul_eq_zero h2 hX1 h₁)
    (Prod.ext (eq_zero_of_trace_mul_eq_zero h2 hX2 h₂) (eq_zero_of_trace_mul_eq_zero h2 hX3 h₃)))
    (eq_zero_of_tensorPairing_eq_zero h₀)

/-- The form is non-degenerate when `2` is invertible and no parameter vanishes. -/
theorem dTwoOneForm_nondegenerate (h2 : (2 : F) ≠ 0) {σ₁ σ₂ σ₃ : F} (h₁ : σ₁ ≠ 0) (h₂ : σ₂ ≠ 0)
    (h₃ : σ₃ ≠ 0) : (dTwoOneForm σ₁ σ₂ σ₃).Nondegenerate := by
  have hz : (0 : Matrix (Fin 2) (Fin 2) F) 0 0 + (0 : Matrix (Fin 2) (Fin 2) F) 1 1 = 0 := by
    simp
  have h23 : σ₂ * σ₃ ≠ 0 := mul_ne_zero h₂ h₃
  have h13 : σ₁ * σ₃ ≠ 0 := mul_ne_zero h₁ h₃
  have h12 : σ₁ * σ₂ ≠ 0 := mul_ne_zero h₁ h₂
  have h123 : 2 * (σ₁ * σ₂ * σ₃) ≠ 0 := mul_ne_zero h2 (mul_ne_zero h12 h₃)
  constructor
  · intro x hx
    refine Subtype.ext (eq_zero_of_trace_of_tensorPairing h2 x.2 (fun A hA => ?_) (fun A hA => ?_)
      (fun A hA => ?_) fun U => ?_)
    · have := hx ⟨((A, 0, 0), 0), matrix_mem_dTwoOneSubmodule hA hz hz⟩
      simpa [dTwoOneForm_apply, dTwoOneAmbientForm_apply, tensorPairing_zero_right, h₂, h₃]
        using this
    · have := hx ⟨((0, A, 0), 0), matrix_mem_dTwoOneSubmodule hz hA hz⟩
      simpa [dTwoOneForm_apply, dTwoOneAmbientForm_apply, tensorPairing_zero_right, h₁, h₃]
        using this
    · have := hx ⟨((0, 0, A), 0), matrix_mem_dTwoOneSubmodule hz hz hA⟩
      simpa [dTwoOneForm_apply, dTwoOneAmbientForm_apply, tensorPairing_zero_right, h₁, h₂]
        using this
    · have := hx ⟨((0, 0, 0), U), tensor_mem_dTwoOneSubmodule U⟩
      simpa [dTwoOneForm_apply, dTwoOneAmbientForm_apply, h2, h₁, h₂, h₃] using this
  · intro y hy
    refine Subtype.ext (eq_zero_of_trace_of_tensorPairing h2 y.2 (fun A hA => ?_) (fun A hA => ?_)
      (fun A hA => ?_) fun U => ?_)
    · have := hy ⟨((A, 0, 0), 0), matrix_mem_dTwoOneSubmodule hA hz hz⟩
      rw [Matrix.trace_mul_comm]
      simpa [dTwoOneForm_apply, dTwoOneAmbientForm_apply, tensorPairing_zero_left, h₂, h₃]
        using this
    · have := hy ⟨((0, A, 0), 0), matrix_mem_dTwoOneSubmodule hz hA hz⟩
      rw [Matrix.trace_mul_comm]
      simpa [dTwoOneForm_apply, dTwoOneAmbientForm_apply, tensorPairing_zero_left, h₁, h₃]
        using this
    · have := hy ⟨((0, 0, A), 0), matrix_mem_dTwoOneSubmodule hz hz hA⟩
      rw [Matrix.trace_mul_comm]
      simpa [dTwoOneForm_apply, dTwoOneAmbientForm_apply, tensorPairing_zero_left, h₁, h₂]
        using this
    · have := hy ⟨((0, 0, 0), U), tensor_mem_dTwoOneSubmodule U⟩
      rw [tensorPairing_comm, neg_eq_zero]
      simpa [dTwoOneForm_apply, dTwoOneAmbientForm_apply, h2, h₁, h₂, h₃] using this

/-- The Lie superalgebra `dTwoOne σ₁ σ₂ σ₃` with the form `dTwoOneForm σ₁ σ₂ σ₃` is metrized
over a field in which `2` is invertible, when no parameter vanishes. -/
theorem dTwoOne_isMetrized (h2 : (2 : F) ≠ 0) (σ₁ σ₂ σ₃ : F) (hσ : σ₁ + σ₂ + σ₃ = 0)
    (h₁ : σ₁ ≠ 0) (h₂ : σ₂ ≠ 0) (h₃ : σ₃ ≠ 0) :
    (dTwoOne σ₁ σ₂ σ₃ hσ).IsMetrized (dTwoOneForm σ₁ σ₂ σ₃) where
  nondegenerate := dTwoOneForm_nondegenerate h2 h₁ h₂ h₃
  even := dTwoOne_isEvenForm σ₁ σ₂ σ₃ hσ
  supersymmetric := dTwoOne_isSupersymmetricForm σ₁ σ₂ σ₃ hσ
  invariant := dTwoOne_isInvariantForm σ₁ σ₂ σ₃ hσ

end Nondegenerate

end LieSuperalgebraB
