import Canon.Lemmas.LieSuper.Classical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Simplicity of `D(2,1;α)`

The Lie superalgebra `LieSuperalgebraB.dTwoOne σ₁ σ₂ σ₃` on
`sl(2) × sl(2) × sl(2) × (k² ⊗ k² ⊗ k²)` is simple over a field in which `2` is invertible when
none of the three parameters vanishes.

* `LieSuperalgebraB.dTwoOneBracket_matrix_tensor`, `LieSuperalgebraB.dTwoOneBracket_matrix_matrix`,
  `LieSuperalgebraB.dTwoOneBracket_tensor_tensor`: the brackets of triples of matrices and of
  tensors.
* `LieSuperalgebraB.dTwoOne_ideal_eq`: a graded subspace stable under all brackets is zero or
  everything.  If it contains a nonzero tensor, it contains all tensors, because the three copies
  of `sl(2)` move a tensor with a nonzero entry to every basis tensor, and then it contains the
  pairings of all tensors, which give each copy of `sl(2)` when its parameter is not zero; if it
  contains no nonzero tensor, it consists of triples of matrices that act by zero on all tensors,
  and these vanish.
* `LieSuperalgebraB.dTwoOne_isSimple`: simplicity.
-/

namespace LieSuperalgebraB

open Matrix

/-! ### Brackets of matrices and tensors -/

section Bracket

variable {R : Type*} [CommRing R]

/-- Exchanging the first two indices of the zero tensor gives zero. -/
theorem swapLeft_zero : swapLeft (0 : Tensor₃ R) = 0 :=
  rfl

/-- Exchanging the first and the last index of the zero tensor gives zero. -/
theorem swapOuter_zero : swapOuter (0 : Tensor₃ R) = 0 :=
  rfl

/-- The zero matrix acts as zero on the first index of a tensor. -/
theorem actFirst_zero_left (T : Tensor₃ R) : actFirst (0 : Matrix (Fin 2) (Fin 2) R) T = 0 := by
  funext i j k
  simp [actFirst]

/-- A matrix acting on the first index sends the zero tensor to zero. -/
theorem actFirst_zero_right (A : Matrix (Fin 2) (Fin 2) R) : actFirst A (0 : Tensor₃ R) = 0 := by
  funext i j k
  simp [actFirst]

/-- The pairing in the first index of the zero tensor with any tensor is zero. -/
theorem pairFirst_zero_left (U : Tensor₃ R) : pairFirst (0 : Tensor₃ R) U = 0 := by
  have h : contractFirst (0 : Tensor₃ R) U = 0 := by
    ext i i'
    simp [contractFirst]
  simp [pairFirst, h]

/-- The pairing in the first index of any tensor with the zero tensor is zero. -/
theorem pairFirst_zero_right (T : Tensor₃ R) : pairFirst T (0 : Tensor₃ R) = 0 := by
  have h : contractFirst T (0 : Tensor₃ R) = 0 := by
    ext i i'
    simp [contractFirst]
  simp [pairFirst, h]

/-- The bracket of a triple of matrices and a tensor: the matrices act on the three indices. -/
theorem dTwoOneBracket_matrix_tensor (σ₁ σ₂ σ₃ : R) (A B C : Matrix (Fin 2) (Fin 2) R)
    (T : Tensor₃ R) :
    dTwoOneBracket σ₁ σ₂ σ₃ ((A, B, C), 0) ((0, 0, 0), T) =
      ((0, 0, 0), actFirst A T + swapLeft (actFirst B (swapLeft T)) +
        swapOuter (actFirst C (swapOuter T))) := by
  simp [dTwoOneBracket, pairFirst_zero_left, actFirst_zero_left, swapLeft_zero, swapOuter_zero]

/-- The bracket of a tensor and a triple of matrices. -/
theorem dTwoOneBracket_tensor_matrix (σ₁ σ₂ σ₃ : R) (T : Tensor₃ R)
    (A B C : Matrix (Fin 2) (Fin 2) R) :
    dTwoOneBracket σ₁ σ₂ σ₃ ((0, 0, 0), T) ((A, B, C), 0) =
      ((0, 0, 0), -(actFirst A T + swapLeft (actFirst B (swapLeft T)) +
        swapOuter (actFirst C (swapOuter T)))) := by
  simp [dTwoOneBracket, pairFirst_zero_right, actFirst_zero_left, swapLeft_zero, swapOuter_zero]

/-- The bracket of two triples of matrices: the commutator in each place. -/
theorem dTwoOneBracket_matrix_matrix (σ₁ σ₂ σ₃ : R) (A B C A' B' C' : Matrix (Fin 2) (Fin 2) R) :
    dTwoOneBracket σ₁ σ₂ σ₃ ((A, B, C), 0) ((A', B', C'), 0) =
      ((A * A' - A' * A, B * B' - B' * B, C * C' - C' * C), 0) := by
  simp [dTwoOneBracket, pairFirst_zero_left, actFirst_zero_right, swapLeft_zero, swapOuter_zero]

/-- The bracket of two tensors: the three pairings with the three parameters. -/
theorem dTwoOneBracket_tensor_tensor (σ₁ σ₂ σ₃ : R) (T U : Tensor₃ R) :
    dTwoOneBracket σ₁ σ₂ σ₃ ((0, 0, 0), T) ((0, 0, 0), U) =
      ((σ₁ • pairFirst T U, σ₂ • pairFirst (swapLeft T) (swapLeft U),
        σ₃ • pairFirst (swapOuter T) (swapOuter U)), 0) := by
  simp [dTwoOneBracket, actFirst_zero_left, swapLeft_zero, swapOuter_zero]

/-- A tensor without matrices lies in `dTwoOneSubmodule`. -/
theorem tensor_mem_dTwoOneSubmodule (T : Tensor₃ R) :
    (((0, 0, 0), T) : DTwoOneSpace R) ∈ dTwoOneSubmodule R :=
  mem_dTwoOneSubmodule.2 (by simp)

/-- A triple of matrices of trace zero lies in `dTwoOneSubmodule`. -/
theorem matrix_mem_dTwoOneSubmodule {A B C : Matrix (Fin 2) (Fin 2) R} (hA : A 0 0 + A 1 1 = 0)
    (hB : B 0 0 + B 1 1 = 0) (hC : C 0 0 + C 1 1 = 0) :
    (((A, B, C), 0) : DTwoOneSpace R) ∈ dTwoOneSubmodule R :=
  mem_dTwoOneSubmodule.2 ⟨hA, hB, hC⟩

/-- The basis tensor `e_a ⊗ e_b ⊗ e_c`. -/
def tensorUnit (R : Type*) [CommRing R] (a b c : Fin 2) : Tensor₃ R :=
  fun i j k => if i = a ∧ j = b ∧ k = c then 1 else 0

/-- Exchanging the first two indices sends the basis tensor `e_a ⊗ e_b ⊗ e_c` to `e_b ⊗ e_a ⊗ e_c`.
-/
theorem swapLeft_tensorUnit (a b c : Fin 2) :
    swapLeft (tensorUnit R a b c) = tensorUnit R b a c := by
  funext i j k
  exact if_congr ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩ rfl rfl

/-- Exchanging the first and the last index sends the basis tensor `e_a ⊗ e_b ⊗ e_c` to `e_c ⊗ e_b ⊗
e_a`. -/
theorem swapOuter_tensorUnit (a b c : Fin 2) :
    swapOuter (tensorUnit R a b c) = tensorUnit R c b a := by
  funext i j k
  exact if_congr ⟨fun h => ⟨h.2.2, h.2.1, h.1⟩, fun h => ⟨h.2.2, h.2.1, h.1⟩⟩ rfl rfl

/-- The pairing of `e₀ ⊗ e₀ ⊗ e₀` and `e₀ ⊗ e₁ ⊗ e₁` in the first index is twice the upper
triangular matrix unit. -/
theorem pairFirst_tensorUnit_upper :
    pairFirst (tensorUnit R 0 0 0) (tensorUnit R 0 1 1) = (2 : R) • !![0, 1; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply, tensorUnit]
  norm_num

/-- The pairing of `e₀ ⊗ e₀ ⊗ e₀` and `e₁ ⊗ e₀ ⊗ e₁` in the first index vanishes. -/
theorem pairFirst_tensorUnit_left :
    pairFirst (tensorUnit R 0 0 0) (tensorUnit R 1 0 1) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply, tensorUnit]

/-- The pairing of `e₀ ⊗ e₀ ⊗ e₀` and `e₁ ⊗ e₁ ⊗ e₀` in the first index vanishes. -/
theorem pairFirst_tensorUnit_outer :
    pairFirst (tensorUnit R 0 0 0) (tensorUnit R 1 1 0) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply, tensorUnit]

/-- The tensor whose entries with first index `a` are those of `T` with first index `b`, and
whose other entries vanish: the matrix unit `E_ab` acting on the first index. -/
def unitFirst (a b : Fin 2) (T : Tensor₃ R) : Tensor₃ R :=
  fun i j k => if i = a then T b j k else 0

/-- A property of tensors that is preserved by the matrices of trace zero acting on the first
index is preserved by the matrix units acting on the first index. -/
theorem unitFirst_mem {P : Tensor₃ R → Prop}
    (h : ∀ A : Matrix (Fin 2) (Fin 2) R, A 0 0 + A 1 1 = 0 → ∀ T, P T → P (actFirst A T))
    (a b : Fin 2) {T : Tensor₃ R} (hT : P T) : P (unitFirst a b T) := by
  have h01 : ∀ T, P T → P (unitFirst 0 1 T) := fun T hT => by
    have e : unitFirst 0 1 T = actFirst !![0, 1; 0, 0] T := by
      funext i j k
      fin_cases i <;> simp [unitFirst, actFirst_apply]
    rw [e]
    exact h _ (by simp) T hT
  have h10 : ∀ T, P T → P (unitFirst 1 0 T) := fun T hT => by
    have e : unitFirst 1 0 T = actFirst !![0, 0; 1, 0] T := by
      funext i j k
      fin_cases i <;> simp [unitFirst, actFirst_apply]
    rw [e]
    exact h _ (by simp) T hT
  have h00 : unitFirst 0 0 T = unitFirst 0 1 (unitFirst 1 0 T) := by
    funext i j k
    simp [unitFirst]
  have h11 : unitFirst 1 1 T = unitFirst 1 0 (unitFirst 0 1 T) := by
    funext i j k
    simp [unitFirst]
  fin_cases a <;> fin_cases b
  · change P (unitFirst 0 0 T)
    rw [h00]
    exact h01 _ (h10 _ hT)
  · exact h01 _ hT
  · exact h10 _ hT
  · change P (unitFirst 1 1 T)
    rw [h11]
    exact h10 _ (h01 _ hT)

end Bracket

/-! ### Simplicity -/

section Simple

variable {F : Type*} [Field F]

/-- A subspace of `2 × 2` matrices that is stable under the commutators with the matrices of
trace zero and contains the upper triangular matrix unit contains all matrices of trace zero. -/
theorem mem_of_upper_mem {K : Submodule F (Matrix (Fin 2) (Fin 2) F)} (h2 : (2 : F) ≠ 0)
    (hK : ∀ A : Matrix (Fin 2) (Fin 2) F, A 0 0 + A 1 1 = 0 → ∀ X ∈ K, A * X - X * A ∈ K)
    (hE : !![0, 1; 0, 0] ∈ K) (A : Matrix (Fin 2) (Fin 2) F) (hA : A 0 0 + A 1 1 = 0) :
    A ∈ K := by
  have hH : !![-1, 0; 0, 1] ∈ K := by
    have h := hK !![0, 0; 1, 0] (by simp) _ hE
    have e : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) F) * !![0, 1; 0, 0] -
        !![0, 1; 0, 0] * !![0, 0; 1, 0] = !![-1, 0; 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rwa [e] at h
  have hF : !![0, 0; -2, 0] ∈ K := by
    have h := hK !![0, 0; 1, 0] (by simp) _ hH
    have e : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) F) * !![-1, 0; 0, 1] -
        !![-1, 0; 0, 1] * !![0, 0; 1, 0] = !![0, 0; -2, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      norm_num
    rwa [e] at h
  have e : A = A 0 1 • !![0, 1; 0, 0] + (-A 0 0) • !![-1, 0; 0, 1] +
      (-A 1 0 / 2) • !![0, 0; -2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp
    · simp
    · simp
      field_simp
    · simp
      linear_combination hA
  rw [e]
  exact K.add_mem (K.add_mem (K.smul_mem _ hE) (K.smul_mem _ hH)) (K.smul_mem _ hF)

/-- A graded subspace of `sl(2) × sl(2) × sl(2) × (k² ⊗ k² ⊗ k²)` that is stable under the
brackets of `D(2,1;α)` with all elements is zero or everything, when none of the three parameters
vanishes. -/
theorem dTwoOne_ideal_eq (h2 : (2 : F) ≠ 0) {σ₁ σ₂ σ₃ : F} (h₁ : σ₁ ≠ 0) (h₂ : σ₂ ≠ 0)
    (h₃ : σ₃ ≠ 0) (I : Submodule F (DTwoOneSpace F)) (hle : I ≤ dTwoOneSubmodule F)
    (hgr : ∀ X ∈ I, (((0, 0, 0), X.2) : DTwoOneSpace F) ∈ I)
    (hbr : ∀ X ∈ dTwoOneSubmodule F, ∀ Y ∈ I, dTwoOneBracket σ₁ σ₂ σ₃ X Y ∈ I) :
    I = ⊥ ∨ I = dTwoOneSubmodule F := by
  by_cases hN : ∃ T : Tensor₃ F, T ≠ 0 ∧ (((0, 0, 0), T) : DTwoOneSpace F) ∈ I
  · right
    obtain ⟨T, hT0, hT⟩ := hN
    have hact1 : ∀ A : Matrix (Fin 2) (Fin 2) F, A 0 0 + A 1 1 = 0 → ∀ U : Tensor₃ F,
        (((0, 0, 0), U) : DTwoOneSpace F) ∈ I →
        (((0, 0, 0), actFirst A U) : DTwoOneSpace F) ∈ I := by
      intro A hA U hU
      have h := hbr _ (matrix_mem_dTwoOneSubmodule (B := 0) (C := 0) hA (by simp) (by simp)) _ hU
      rw [dTwoOneBracket_matrix_tensor] at h
      simpa [actFirst_zero_left, swapLeft_zero, swapOuter_zero] using h
    have hact2 : ∀ A : Matrix (Fin 2) (Fin 2) F, A 0 0 + A 1 1 = 0 → ∀ U : Tensor₃ F,
        (((0, 0, 0), U) : DTwoOneSpace F) ∈ I →
        (((0, 0, 0), swapLeft (actFirst A (swapLeft U))) : DTwoOneSpace F) ∈ I := by
      intro A hA U hU
      have h := hbr _ (matrix_mem_dTwoOneSubmodule (A := 0) (C := 0) (by simp) hA (by simp)) _ hU
      rw [dTwoOneBracket_matrix_tensor] at h
      simpa [actFirst_zero_left, swapLeft_zero, swapOuter_zero] using h
    have hact3 : ∀ A : Matrix (Fin 2) (Fin 2) F, A 0 0 + A 1 1 = 0 → ∀ U : Tensor₃ F,
        (((0, 0, 0), U) : DTwoOneSpace F) ∈ I →
        (((0, 0, 0), swapOuter (actFirst A (swapOuter U))) : DTwoOneSpace F) ∈ I := by
      intro A hA U hU
      have h := hbr _ (matrix_mem_dTwoOneSubmodule (A := 0) (B := 0) (by simp) (by simp) hA) _ hU
      rw [dTwoOneBracket_matrix_tensor] at h
      simpa [actFirst_zero_left, swapLeft_zero, swapOuter_zero] using h
    obtain ⟨i, j, k, hijk⟩ : ∃ i j k, T i j k ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hT0 (funext fun i => funext fun j => funext fun k => hcon i j k)
    have hunit : ∀ a b c : Fin 2, (((0, 0, 0), tensorUnit F a b c) : DTwoOneSpace F) ∈ I := by
      intro a b c
      have h1 : (((0, 0, 0), unitFirst a i T) : DTwoOneSpace F) ∈ I :=
        unitFirst_mem (P := fun U => (((0, 0, 0), U) : DTwoOneSpace F) ∈ I) hact1 a i hT
      have h2' : (((0, 0, 0), swapLeft (unitFirst b j (swapLeft (unitFirst a i T)))) :
          DTwoOneSpace F) ∈ I :=
        unitFirst_mem (P := fun U => (((0, 0, 0), swapLeft U) : DTwoOneSpace F) ∈ I)
          (fun A hA U hU => hact2 A hA _ hU) b j (T := swapLeft (unitFirst a i T)) h1
      have h3' : (((0, 0, 0), swapOuter (unitFirst c k (swapOuter (swapLeft (unitFirst b j
          (swapLeft (unitFirst a i T))))))) : DTwoOneSpace F) ∈ I :=
        unitFirst_mem (P := fun U => (((0, 0, 0), swapOuter U) : DTwoOneSpace F) ∈ I)
          (fun A hA U hU => hact3 A hA _ hU) c k
          (T := swapOuter (swapLeft (unitFirst b j (swapLeft (unitFirst a i T))))) h2'
      have e : swapOuter (unitFirst c k (swapOuter (swapLeft (unitFirst b j
          (swapLeft (unitFirst a i T)))))) = T i j k • tensorUnit F a b c := by
        funext x y z
        simp only [unitFirst, swapLeft, swapOuter, tensorUnit, Pi.smul_apply, smul_eq_mul]
        by_cases hx : x = a <;> by_cases hy : y = b <;> by_cases hz : z = c <;> simp [hx, hy, hz]
      rw [e] at h3'
      have h4 := I.smul_mem (T i j k)⁻¹ h3'
      simpa [Prod.smul_mk, smul_smul, inv_mul_cancel₀ hijk] using h4
    have hodd : ∀ U : Tensor₃ F, (((0, 0, 0), U) : DTwoOneSpace F) ∈ I := by
      intro U
      have e : (((0, 0, 0), U) : DTwoOneSpace F) =
          ∑ a, ∑ b, ∑ c, U a b c • (((0, 0, 0), tensorUnit F a b c) : DTwoOneSpace F) := by
        refine Prod.ext ?_ ?_
        · simp [Fin.sum_univ_two]
        · funext x y z
          simp only [Fin.sum_univ_two, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
            tensorUnit, smul_eq_mul]
          fin_cases x <;> fin_cases y <;> fin_cases z <;> simp
      rw [e]
      exact I.sum_mem fun a _ => I.sum_mem fun b _ => I.sum_mem fun c _ =>
        I.smul_mem _ (hunit a b c)
    have hpair : ∀ T U : Tensor₃ F, (((σ₁ • pairFirst T U,
        σ₂ • pairFirst (swapLeft T) (swapLeft U), σ₃ • pairFirst (swapOuter T) (swapOuter U)), 0) :
        DTwoOneSpace F) ∈ I := by
      intro T U
      have h := hbr _ (tensor_mem_dTwoOneSubmodule T) _ (hodd U)
      rwa [dTwoOneBracket_tensor_tensor] at h
    have hE1 : (((!![0, 1; 0, 0], 0, 0), 0) : DTwoOneSpace F) ∈ I := by
      have h := hpair (tensorUnit F 0 0 0) (tensorUnit F 0 1 1)
      rw [swapLeft_tensorUnit, swapLeft_tensorUnit, swapOuter_tensorUnit, swapOuter_tensorUnit,
        pairFirst_tensorUnit_upper, pairFirst_tensorUnit_left, pairFirst_tensorUnit_outer,
        smul_smul] at h
      have h' := I.smul_mem (σ₁ * 2)⁻¹ h
      simpa only [Prod.smul_mk, smul_zero, inv_smul_smul₀ (mul_ne_zero h₁ h2)] using h'
    have hE2 : (((0, !![0, 1; 0, 0], 0), 0) : DTwoOneSpace F) ∈ I := by
      have h := hpair (tensorUnit F 0 0 0) (tensorUnit F 1 0 1)
      rw [swapLeft_tensorUnit, swapLeft_tensorUnit, swapOuter_tensorUnit, swapOuter_tensorUnit,
        pairFirst_tensorUnit_upper, pairFirst_tensorUnit_left, smul_smul] at h
      have h' := I.smul_mem (σ₂ * 2)⁻¹ h
      simpa only [Prod.smul_mk, smul_zero, inv_smul_smul₀ (mul_ne_zero h₂ h2)] using h'
    have hE3 : (((0, 0, !![0, 1; 0, 0]), 0) : DTwoOneSpace F) ∈ I := by
      have h := hpair (tensorUnit F 0 0 0) (tensorUnit F 1 1 0)
      rw [swapLeft_tensorUnit, swapLeft_tensorUnit, swapOuter_tensorUnit, swapOuter_tensorUnit,
        pairFirst_tensorUnit_upper, pairFirst_tensorUnit_outer, smul_smul] at h
      have h' := I.smul_mem (σ₃ * 2)⁻¹ h
      simpa only [Prod.smul_mk, smul_zero, inv_smul_smul₀ (mul_ne_zero h₃ h2)] using h'
    have hall1 : ∀ A : Matrix (Fin 2) (Fin 2) F, A 0 0 + A 1 1 = 0 →
        (((A, 0, 0), 0) : DTwoOneSpace F) ∈ I := by
      intro A hA
      let ι : Matrix (Fin 2) (Fin 2) F →ₗ[F] DTwoOneSpace F :=
        LinearMap.inl F _ (Tensor₃ F) ∘ₗ LinearMap.inl F _ _
      refine mem_of_upper_mem (K := I.comap ι) h2 (fun B hB X hX => ?_)
        (show !![0, 1; 0, 0] ∈ I.comap ι from hE1) A hA
      have h := hbr _ (matrix_mem_dTwoOneSubmodule (B := 0) (C := 0) hB (by simp) (by simp)) _
        (show (((X, 0, 0), 0) : DTwoOneSpace F) ∈ I from hX)
      rw [dTwoOneBracket_matrix_matrix] at h
      simp only [mul_zero, sub_zero] at h
      exact h
    have hall2 : ∀ A : Matrix (Fin 2) (Fin 2) F, A 0 0 + A 1 1 = 0 →
        (((0, A, 0), 0) : DTwoOneSpace F) ∈ I := by
      intro A hA
      let ι : Matrix (Fin 2) (Fin 2) F →ₗ[F] DTwoOneSpace F :=
        LinearMap.inl F _ (Tensor₃ F) ∘ₗ LinearMap.inr F _ _ ∘ₗ LinearMap.inl F _ _
      refine mem_of_upper_mem (K := I.comap ι) h2 (fun B hB X hX => ?_)
        (show !![0, 1; 0, 0] ∈ I.comap ι from hE2) A hA
      have h := hbr _ (matrix_mem_dTwoOneSubmodule (A := 0) (C := 0) (by simp) hB (by simp)) _
        (show (((0, X, 0), 0) : DTwoOneSpace F) ∈ I from hX)
      rw [dTwoOneBracket_matrix_matrix] at h
      simp only [mul_zero, sub_zero] at h
      exact h
    have hall3 : ∀ A : Matrix (Fin 2) (Fin 2) F, A 0 0 + A 1 1 = 0 →
        (((0, 0, A), 0) : DTwoOneSpace F) ∈ I := by
      intro A hA
      let ι : Matrix (Fin 2) (Fin 2) F →ₗ[F] DTwoOneSpace F :=
        LinearMap.inl F _ (Tensor₃ F) ∘ₗ LinearMap.inr F _ _ ∘ₗ LinearMap.inr F _ _
      refine mem_of_upper_mem (K := I.comap ι) h2 (fun B hB X hX => ?_)
        (show !![0, 1; 0, 0] ∈ I.comap ι from hE3) A hA
      have h := hbr _ (matrix_mem_dTwoOneSubmodule (A := 0) (B := 0) (by simp) (by simp) hB) _
        (show (((0, 0, X), 0) : DTwoOneSpace F) ∈ I from hX)
      rw [dTwoOneBracket_matrix_matrix] at h
      simp only [mul_zero, sub_zero] at h
      exact h
    refine le_antisymm hle fun X hX => ?_
    obtain ⟨t1, t2, t3⟩ := mem_dTwoOneSubmodule.1 hX
    have e : X = ((X.1.1, 0, 0), 0) + ((0, X.1.2.1, 0), 0) + ((0, 0, X.1.2.2), 0) +
        ((0, 0, 0), X.2) := by
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;> simp
    rw [e]
    exact I.add_mem (I.add_mem (I.add_mem (hall1 _ t1) (hall2 _ t2)) (hall3 _ t3)) (hodd _)
  · left
    have hN' : ∀ T : Tensor₃ F, (((0, 0, 0), T) : DTwoOneSpace F) ∈ I → T = 0 := fun T hT => by
      by_contra h0
      exact hN ⟨T, h0, hT⟩
    refine eq_bot_iff.2 ?_
    rintro ⟨⟨A, B, C⟩, U⟩ hX
    have hU : U = 0 := hN' _ (hgr _ hX)
    subst hU
    have ht := mem_dTwoOneSubmodule.1 (hle hX)
    obtain ⟨t1, t2, t3⟩ : A 0 0 + A 1 1 = 0 ∧ B 0 0 + B 1 1 = 0 ∧ C 0 0 + C 1 1 = 0 := ht
    have hact : ∀ T : Tensor₃ F, actFirst A T + swapLeft (actFirst B (swapLeft T)) +
        swapOuter (actFirst C (swapOuter T)) = 0 := by
      intro T
      have h := hbr _ (tensor_mem_dTwoOneSubmodule T) _ hX
      rw [dTwoOneBracket_tensor_matrix] at h
      exact neg_eq_zero.1 (hN' _ h)
    have e1 := congrFun (congrFun (congrFun (hact (tensorUnit F 0 0 0)) 1) 0) 0
    have e2 := congrFun (congrFun (congrFun (hact (tensorUnit F 0 0 0)) 0) 1) 0
    have e3 := congrFun (congrFun (congrFun (hact (tensorUnit F 0 0 0)) 0) 0) 1
    have e4 := congrFun (congrFun (congrFun (hact (tensorUnit F 0 0 0)) 0) 0) 0
    have e5 := congrFun (congrFun (congrFun (hact (tensorUnit F 1 1 1)) 0) 1) 1
    have e6 := congrFun (congrFun (congrFun (hact (tensorUnit F 1 1 1)) 1) 0) 1
    have e7 := congrFun (congrFun (congrFun (hact (tensorUnit F 1 1 1)) 1) 1) 0
    have e8 := congrFun (congrFun (congrFun (hact (tensorUnit F 1 0 0)) 1) 0) 0
    have e9 := congrFun (congrFun (congrFun (hact (tensorUnit F 0 1 0)) 0) 1) 0
    simp [actFirst_apply, swapLeft, swapOuter, tensorUnit] at e1 e2 e3 e4 e5 e6 e7 e8 e9
    have hA00 : A 0 0 = 0 := by
      have h : (2 : F) * A 0 0 = 0 := by linear_combination e4 - e8 + t1
      exact (mul_eq_zero.1 h).resolve_left h2
    have hB00 : B 0 0 = 0 := by
      have h : (2 : F) * B 0 0 = 0 := by linear_combination e4 - e9 + t2
      exact (mul_eq_zero.1 h).resolve_left h2
    have hC00 : C 0 0 = 0 := by linear_combination e4 - hA00 - hB00
    have hA11 : A 1 1 = 0 := by linear_combination t1 - hA00
    have hB11 : B 1 1 = 0 := by linear_combination t2 - hB00
    have hC11 : C 1 1 = 0 := by linear_combination t3 - hC00
    have hA : A = 0 := by
      ext i j
      fin_cases i <;> fin_cases j
      exacts [hA00, e5, e1, hA11]
    have hB : B = 0 := by
      ext i j
      fin_cases i <;> fin_cases j
      exacts [hB00, e6, e2, hB11]
    have hC : C = 0 := by
      ext i j
      fin_cases i <;> fin_cases j
      exacts [hC00, e7, e3, hC11]
    rw [Submodule.mem_bot, hA, hB, hC]
    rfl

/-- The Lie superalgebra `dTwoOne σ₁ σ₂ σ₃` is simple over a field in which `2` is invertible
when none of the three parameters vanishes. -/
theorem dTwoOne_isSimple (h2 : (2 : F) ≠ 0) (σ₁ σ₂ σ₃ : F) (hσ : σ₁ + σ₂ + σ₃ = 0) (h₁ : σ₁ ≠ 0)
    (h₂ : σ₂ ≠ 0) (h₃ : σ₃ ≠ 0) : (dTwoOne σ₁ σ₂ σ₃ hσ).IsSimple := by
  have hmap : ∀ (I : Submodule F (dTwoOneSubmodule F)) (Y : DTwoOneSpace F),
      Y ∈ I.map (dTwoOneSubmodule F).subtype ↔
        ∃ hY : Y ∈ dTwoOneSubmodule F, (⟨Y, hY⟩ : dTwoOneSubmodule F) ∈ I := by
    intro I Y
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hY, hy⟩
      exact ⟨⟨Y, hY⟩, hy, rfl⟩
  refine ⟨⟨⟨((!![0, 0; 1, 0], 0, 0), 0),
      matrix_mem_dTwoOneSubmodule (by simp) (by simp) (by simp)⟩,
    ⟨((!![0, 1; 0, 0], 0, 0), 0), matrix_mem_dTwoOneSubmodule (by simp) (by simp) (by simp)⟩,
    fun h => ?_⟩, fun I hI => ?_⟩
  · have h' := congrArg (fun x : dTwoOneSubmodule F => (x : DTwoOneSpace F).1.1 0 0) h
    change (dTwoOneBracket σ₁ σ₂ σ₃ ((!![0, 0; 1, 0], 0, 0), 0)
      ((!![0, 1; 0, 0], 0, 0), 0)).1.1 0 0 = 0 at h'
    rw [dTwoOneBracket_matrix_matrix] at h'
    simp at h'
  · obtain ⟨hgrI, hbrI⟩ := hI
    have key : I.map (dTwoOneSubmodule F).subtype = ⊥ ∨
        I.map (dTwoOneSubmodule F).subtype = dTwoOneSubmodule F := by
      refine dTwoOne_ideal_eq h2 h₁ h₂ h₃ _ (fun Y hY => ((hmap I Y).1 hY).1) ?_ ?_
      · intro X hX
        obtain ⟨hXS, hXI⟩ := (hmap I X).1 hX
        obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (hgrI hXI)
        have hu2 : (u : DTwoOneSpace F).2 = 0 := mem_dTwoOnePart_zero.1 hu.2
        have hv1 : (v : DTwoOneSpace F).1 = 0 := mem_dTwoOnePart_one.1 hv.2
        have huv' : (u : DTwoOneSpace F) + v = X := congrArg Subtype.val huv
        have e : (((0, 0, 0), X.2) : DTwoOneSpace F) = (v : DTwoOneSpace F) := by
          refine Prod.ext hv1.symm ?_
          rw [← huv']
          simp [hu2]
        rw [e]
        exact (hmap I _).2 ⟨v.2, hv.1⟩
      · intro X hXS Y hY
        obtain ⟨hYS, hYI⟩ := (hmap I Y).1 hY
        exact (hmap I _).2 ⟨((dTwoOne σ₁ σ₂ σ₃ hσ).bracket ⟨X, hXS⟩ ⟨Y, hYS⟩).2,
          hbrI ⟨X, hXS⟩ ⟨Y, hYS⟩ hYI⟩
    rcases key with h0 | h1
    · left
      refine eq_bot_iff.2 fun x hx => ?_
      have hx' : (x : DTwoOneSpace F) ∈ I.map (dTwoOneSubmodule F).subtype :=
        (hmap I _).2 ⟨x.2, hx⟩
      rw [h0, Submodule.mem_bot] at hx'
      exact (Submodule.mem_bot F).2 (Subtype.ext hx')
    · right
      refine eq_top_iff.2 fun x _ => ?_
      have hx' : (x : DTwoOneSpace F) ∈ I.map (dTwoOneSubmodule F).subtype := by
        rw [h1]
        exact x.2
      obtain ⟨_, h⟩ := (hmap I _).1 hx'
      exact h

end Simple

end LieSuperalgebraB
