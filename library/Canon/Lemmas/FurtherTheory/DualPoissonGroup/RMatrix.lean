/-
A standard r-matrix of type `A_n` in matrices.
-/
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.TypeA
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.QuantumGroup.DualPoissonGroup
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The r-matrix of type `A_n`

With `ε a b` the element of the matrix unit `e a b` less its trace part, the tensor
`∑_{b < a} ε a b ⊗ ε b a + ½ ∑ ε a a ⊗ ε a a` is the flip of a standard r-matrix of type `A_n`; in
Kronecker products it is the r-matrix of `gl_{n+1}` less a multiple of the identity.

* `FurtherTheory.DualPoissonTypeA.exists_standard`: both statements.
-/

noncomputable section

open CartanMatrix Matrix TensorProduct
open scoped Kronecker

namespace FurtherTheory.DualPoissonTypeA

variable (n : ℕ)

/-- A matrix unit less its trace part, in the Lie algebra of type `A_n`. -/
def slUnit (a b : Fin (n + 1)) : Sl n :=
  ofMatrix n (single a b 1 - (if a = b then ((n : ℂ) + 1)⁻¹ else 0) • 1)

/-- The matrix of `slUnit`. -/
theorem toMatrix_slUnit (a b : Fin (n + 1)) :
    toMatrix n (slUnit n a b) = single a b 1 - (if a = b then ((n : ℂ) + 1)⁻¹ else 0) • 1 := by
  have hN : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  refine toMatrix_ofMatrix n ?_
  rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  split_ifs with h
  · subst h; simp [hN]
  · simp [trace_single_eq_of_ne _ _ _ h]

/-- The entries of `slUnit`. -/
theorem slUnit_apply (a b i j : Fin (n + 1)) :
    toMatrix n (slUnit n a b) i j = (if a = i ∧ b = j then 1 else 0) -
      (if a = b then ((n : ℂ) + 1)⁻¹ else 0) * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i j := by
  rw [toMatrix_slUnit, Matrix.sub_apply, Matrix.smul_apply, single_apply, smul_eq_mul]

/-- An element is the combination of the units with its entries. -/
theorem sum_smul_slUnit (y : Sl n) :
    ∑ a, ∑ b, toMatrix n y a b • slUnit n a b = y := by
  refine toMatrix_injective n ?_
  ext i j
  have ht : ∑ a, toMatrix n y a a = 0 := trace_toMatrix n y
  simp [slUnit_apply, map_sum, map_smul, Matrix.sum_apply, mul_sub, ite_mul,
    ← Finset.sum_mul, ite_and, Finset.sum_sub_distrib, ht]

/-- The bracket with a unit. -/
theorem lie_slUnit (x : Sl n) (a b : Fin (n + 1)) :
    ⁅x, slUnit n a b⁆ =
      ∑ k, (toMatrix n x k a • slUnit n k b - toMatrix n x b k • slUnit n a k) := by
  refine toMatrix_injective n ?_
  ext i j
  simp [toMatrix_lie, slUnit_apply, map_sum, map_sub, map_smul, Matrix.sum_apply,
    Matrix.mul_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, ite_and, Matrix.one_apply]
  split_ifs <;> ring

/-- The invariant tensor. -/
theorem isInvariantPairing_slUnit :
    LieAlgebra.IsInvariantPairing ℂ (∑ a, ∑ b, slUnit n a b ⊗ₜ[ℂ] slUnit n b a) := by
  refine ⟨?_, fun x => ?_, ?_, fun y => ?_⟩
  · simp only [map_sum, TensorProduct.comm_tmul]
    exact Finset.sum_comm
  · simp only [lie_sum, TensorProduct.LieModule.lie_tmul_right, lie_slUnit, sum_tmul, tmul_sum,
      sub_tmul, tmul_sub, ← smul_tmul', tmul_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ a, ∑ b, ∑ k, toMatrix n x k a • slUnit n k b ⊗ₜ[ℂ] slUnit n b a =
        ∑ a, ∑ b, ∑ k, toMatrix n x a k • slUnit n a b ⊗ₜ[ℂ] slUnit n b k := by
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
    have h2 : ∑ a, ∑ b, ∑ k, toMatrix n x b k • slUnit n a k ⊗ₜ[ℂ] slUnit n b a =
        ∑ a, ∑ b, ∑ k, toMatrix n x k b • slUnit n a b ⊗ₜ[ℂ] slUnit n k a :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [h1, h2]
    abel
  · intro ξ η he
    have key : ∀ ζ : Module.Dual ℂ (Sl n),
        TensorProduct.lid ℂ (Sl n) (ζ.rTensor (Sl n) (∑ a, ∑ b, slUnit n a b ⊗ₜ[ℂ] slUnit n b a)) =
          ∑ a, ∑ b, ζ (slUnit n a b) • slUnit n b a := fun ζ => by simp
    simp only [key] at he
    have hz : ∀ ζ : Module.Dual ℂ (Sl n), ∑ a, ζ (slUnit n a a) = 0 := fun ζ => by
      rw [← map_sum, show ∑ a, slUnit n a a = 0 from toMatrix_injective n ?_, map_zero]
      ext i j
      have hN : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
      simp [slUnit_apply, map_sum, Matrix.sum_apply, ite_and, hN, Matrix.one_apply]
    have hval : ∀ (ζ : Module.Dual ℂ (Sl n)) c d,
        toMatrix n (∑ a, ∑ b, ζ (slUnit n a b) • slUnit n b a) d c = ζ (slUnit n c d) := by
      intro ζ c d
      simp [map_sum, map_smul, slUnit_apply, Matrix.sum_apply, mul_sub,
        ite_and, ← Finset.sum_mul, Finset.sum_sub_distrib, hz]
    refine LinearMap.ext fun y => ?_
    have h : ∀ a b, ξ (slUnit n a b) = η (slUnit n a b) := fun a b => by
      rw [← hval ξ, ← hval η, he]
    rw [← sum_smul_slUnit n y]
    simp [map_sum, h]
  · refine ⟨(Matrix.traceLinearMap (Fin (n + 1)) ℂ ℂ) ∘ₗ
      LinearMap.mulLeft ℂ (toMatrix n y) ∘ₗ toMatrix n, ?_⟩
    have h : ∀ a b, Matrix.trace (toMatrix n y * toMatrix n (slUnit n a b)) = toMatrix n y b a :=
      fun a b => by simp [toMatrix_slUnit, mul_sub, trace_mul_single, apply_ite Matrix.trace,
        trace_toMatrix]
    conv_rhs => rw [← sum_smul_slUnit n y]
    simp [h]
    exact Finset.sum_comm

variable {n}

/-- A unit above the diagonal is in `𝔫₊`, below it in `𝔫₋`, on it in `𝔥`. -/
theorem slUnit_mem :
    (∀ a b, a < b → slUnit n a b ∈ posNilradical (CartanMatrix.A n)) ∧
      (∀ a b, b < a → slUnit n a b ∈ negNilradical (CartanMatrix.A n)) ∧
      ∀ a, slUnit n a a ∈ cartanSpan (CartanMatrix.A n) := by
  refine ⟨fun a b h => (mem_posNilradical_iff n _).2 fun i j hij => ?_,
    fun a b h => (mem_negNilradical_iff n _).2 fun i j hij => ?_, fun a => ?_⟩
  · rw [toMatrix_slUnit, if_neg h.ne, zero_smul, sub_zero, single_apply, if_neg]
    rintro ⟨rfl, rfl⟩
    rw [Fin.lt_def] at h
    omega
  · rw [transpose_apply, toMatrix_slUnit, if_neg h.ne', zero_smul, sub_zero, single_apply, if_neg]
    rintro ⟨rfl, rfl⟩
    rw [Fin.lt_def] at h
    omega
  · have hoff : ∀ i j, i ≠ j → entry n (single a a 1 - ((n : ℂ) + 1)⁻¹ • 1)
        i j = 0 := fun i j h => by
      unfold entry
      split_ifs with h'
      · simp [single_apply, Fin.ext_iff, h]
        intro h1 h2
        exact absurd (h1.symm.trans h2) h
      · rfl
    rw [slUnit, if_pos rfl, ofMatrix_apply,
      Finset.sum_eq_zero (s := Finset.range n) (f := fun i => ∑ d ∈ Finset.range n, _) fun i _ =>
        Finset.sum_eq_zero fun d _ => by
          rw [hoff _ _ (by omega), hoff _ _ (by omega)]; simp, add_zero]
    refine Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨l, Finset.mem_range.1 hl⟩, ?_⟩)
    simp [natH, Finset.mem_range.1 hl]

variable (n)

/-- The Kronecker product of the matrices of the two factors. -/
def kron : Sl n ⊗[ℂ] Sl n →ₗ[ℂ]
    Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) ℂ :=
  TensorProduct.lift
    ((Matrix.kroneckerBilinear (R := ℂ) (α := ℂ)).compl₁₂ (toMatrix n) (toMatrix n))

/-- **A standard r-matrix of type `A_n`**, with the factors exchanged, and its Kronecker matrix. -/
theorem exists_standard :
    ∃ r, IsStandardRMatrix (CartanMatrix.A n) (TensorProduct.comm ℂ (Sl n) (Sl n) r) ∧
      kron n r = (∑ a, ∑ b, if b < a then single a b (1 : ℂ) ⊗ₖ single b a 1 else 0) +
        (2⁻¹ : ℂ) • (∑ a : Fin (n + 1), single a a (1 : ℂ) ⊗ₖ single a a 1) -
          (2 * ((n : ℂ) + 1))⁻¹ • 1 := by
  obtain ⟨hp, hn, hh⟩ := slUnit_mem (n := n)
  let T : Fin (n + 1) → Fin (n + 1) → Sl n ⊗[ℂ] Sl n := fun a b => slUnit n a b ⊗ₜ slUnit n b a
  let r : Sl n ⊗[ℂ] Sl n := (∑ a, ∑ b, if b < a then T a b else 0) + (2⁻¹ : ℂ) • ∑ a, T a a
  refine ⟨r, ⟨?_, ?_⟩, ?_⟩
  · have h : ∀ a b, (if b < a then T a b else 0) + (if a < b then T a b else 0) +
        (if a = b then T a b else 0) = T a b := fun a b => by
      rcases lt_trichotomy a b with h | h | h
      · simp [h, h.not_gt, h.ne]
      · simp [h]
      · simp [h, h.not_gt, h.ne']
    have hc : TensorProduct.comm ℂ (Sl n) (Sl n) ((∑ a, ∑ b, if b < a then T a b else 0) +
          (2⁻¹ : ℂ) • ∑ a, T a a) =
        (∑ a, ∑ b, if a < b then T a b else 0) + (2⁻¹ : ℂ) • ∑ a, T a a := by
      simp only [map_add, map_smul, map_sum, apply_ite, map_zero, T, TensorProduct.comm_tmul]
      rw [Finset.sum_comm]
    convert isInvariantPairing_slUnit n using 1
    rw [← show (∑ a, ∑ b, (if b < a then T a b else 0)) + (∑ a, ∑ b, if a < b then T a b else 0) +
        ∑ a, T a a = ∑ a, ∑ b, slUnit n a b ⊗ₜ[ℂ] slUnit n b a by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show T a a = ∑ b, if a = b then T a b else 0 by simp, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => h a b]
    simp only [r]
    rw [hc, map_add, map_smul]
    simp only [map_sum, apply_ite, map_zero, T, TensorProduct.comm_tmul]
    rw [Finset.sum_comm (f := fun a b => if a < b then slUnit n b a ⊗ₜ[ℂ] slUnit n a b else 0)]
    module
  · simp only [r, map_add, map_smul, map_sum, apply_ite, map_zero, T, TensorProduct.comm_tmul]
    refine add_mem (Submodule.mem_sup_left (sum_mem fun a _ => sum_mem fun b _ => ?_))
      (Submodule.smul_mem _ _ (sum_mem fun a _ => Submodule.mem_sup_right ?_))
    · split_ifs with h
      · exact Submodule.subset_span ⟨_, hp b a h, _, hn a b h, rfl⟩
      · exact zero_mem _
    · rw [show slUnit n a a ⊗ₜ[ℂ] slUnit n a a = (2⁻¹ : ℂ) •
        (slUnit n a a ⊗ₜ[ℂ] slUnit n a a + slUnit n a a ⊗ₜ[ℂ] slUnit n a a) by module]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hh a, _, hh a, rfl⟩)
  · have hk : ∀ x y, kron n (x ⊗ₜ y) = toMatrix n x ⊗ₖ toMatrix n y := fun x y => rfl
    have hN : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have h1 : ∑ a, single a a (1 : ℂ) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
      ext i j
      simp [Matrix.sum_apply, single_apply, Matrix.one_apply, ite_and]
    have ho : ∀ a b, kron n (if b < a then T a b else 0) =
        if b < a then single a b (1 : ℂ) ⊗ₖ single b a 1 else 0 := fun a b => by
      split_ifs with h
      · simp [T, hk, toMatrix_slUnit, h.ne, h.ne']
      · exact map_zero _
    let B := Matrix.kroneckerBilinear (R := ℂ) (α := ℂ) (l := Fin (n + 1)) (m := Fin (n + 1))
      (n := Fin (n + 1)) (p := Fin (n + 1))
    have hdiag : ∑ a, kron n (T a a) =
        (∑ a : Fin (n + 1), single a a (1 : ℂ) ⊗ₖ single a a 1) - ((n : ℂ) + 1)⁻¹ • 1 := by
      calc ∑ a, kron n (T a a)
          = ∑ a, B (single a a 1 - ((n : ℂ) + 1)⁻¹ • 1) (single a a 1 - ((n : ℂ) + 1)⁻¹ • 1) :=
            Finset.sum_congr rfl fun a _ => by rw [hk, toMatrix_slUnit, if_pos rfl]; rfl
        _ = (∑ a, B (single a a 1) (single a a 1)) - ((n : ℂ) + 1)⁻¹ • B (∑ a, single a a 1) 1 -
            ((n : ℂ) + 1)⁻¹ • B 1 (∑ a, single a a 1) +
              (((n : ℂ) + 1) * ((n : ℂ) + 1)⁻¹ ^ 2) • B 1 1 := by
            simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, map_sum,
              LinearMap.coe_sum, Finset.sum_apply, Finset.sum_sub_distrib, Finset.smul_sum,
              smul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            module
        _ = _ := by
            rw [h1, show B 1 1 = 1 from one_kronecker_one]
            rw [show (∑ a, B (single a a 1) (single a a 1)) =
              ∑ a : Fin (n + 1), single a a (1 : ℂ) ⊗ₖ single a a 1 from rfl]
            match_scalars
            · rfl
            · field_simp
              ring
    simp only [r, map_add, map_smul, map_sum, ho, hdiag, smul_sub, smul_smul]
    match_scalars <;> field_simp

end FurtherTheory.DualPoissonTypeA

end
