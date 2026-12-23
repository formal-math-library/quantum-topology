import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Determinants of divisions with remainder

Divisions of polynomials with remainder by different divisors of the same degree have the same
determinant.
-/

open Module Polynomial

namespace FurtherProofs.SeidelSmith

variable {ι κ V Z : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
  [Fintype ι] [DecidableEq ι]

/-- A linear map that differs from the identity by a nilpotent one has determinant one. -/
theorem det_one_add_of_isNilpotent [FiniteDimensional ℂ V] {T : End ℂ V} (hT : IsNilpotent T) :
    LinearMap.det (1 + T) = 1 := by
  have h := (-T).eval_charpoly 1
  rw [hT.neg.charpoly_eq_X_pow_finrank] at h
  simpa using h.symm

/-- Let `S` and `S₀` be linear maps to polynomials that differ by terms of lower degree.  If `S₀` is
bijective, so is `S`, and they have the same determinants. -/
theorem bijective_and_det_comp_eq (b : Basis ι ℂ V) {j : V →ₗ[ℂ] κ → ℂ[X]}
    (hj : Function.Injective j) {N : ℕ} (hN : ∀ v i, (j v i).degree < N) {S₀ S : Z →ₗ[ℂ] V}
    (h₀ : Function.Bijective S₀) (h : ∀ (k : ℕ) z, (∀ i, (j (S₀ z) i).degree < (k + 1 : ℕ)) →
      ∀ i, (j (S z) i - j (S₀ z) i).degree < k) :
    Function.Bijective S ∧ ∀ z : ι → Z, b.det (S ∘ z) = b.det (S₀ ∘ z) := by
  have := b.finiteDimensional_of_finite
  let e := LinearEquiv.ofBijective S₀ h₀
  let T : End ℂ V := S ∘ₗ e.symm.toLinearMap - 1
  have hT : ∀ z, (1 + T) (S₀ z) = S z := fun z => by
    have h1 : e.symm (S₀ z) = z := e.symm_apply_apply z
    simp [T, h1]
  have h1 : ∀ k ≤ N, ∀ v i, (j ((T ^ k) v) i).degree < (N - k : ℕ) := fun k => by
    induction k with
    | zero => exact fun _ v i => hN v i
    | succ k ih =>
      intro hk v i
      have h2 : e (e.symm ((T ^ k) v)) = (T ^ k) v := e.apply_symm_apply _
      have h3 := h (N - (k + 1)) (e.symm ((T ^ k) v)) (fun i => by
        change (j (e _) i).degree < _
        rw [h2, show N - (k + 1) + 1 = N - k by omega]
        exact ih (by omega) v i) i
      change (j (S _) i - j (e _) i).degree < _ at h3
      rw [h2] at h3
      rw [pow_succ', Module.End.mul_apply]
      simpa [T] using h3
  have h2 : IsNilpotent T := ⟨N, LinearMap.ext fun v => hj (funext fun i => by
    have h3 := h1 N le_rfl v i
    rw [Nat.sub_self, Nat.cast_zero, Nat.WithBot.lt_zero_iff, degree_eq_bot] at h3
    rw [h3]
    simp)⟩
  have h3 := det_one_add_of_isNilpotent h2
  have h4 : S = (1 + T) ∘ₗ S₀ := LinearMap.ext fun z => (hT z).symm
  refine ⟨?_, fun z => ?_⟩
  · rw [h4, LinearMap.coe_comp]
    refine Function.Bijective.comp ?_ h₀
    exact (LinearMap.equivOfDetNeZero (1 + T) (by rw [h3]; exact one_ne_zero)).bijective
  · rw [h4, LinearMap.coe_comp, Function.comp_assoc, b.det_comp, h3, one_mul]

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁] [AddCommGroup V₂]
  [Module ℂ V₂] [FiniteDimensional ℂ V₂]

/-- Let `S` put together quotients and remainders and let `ρ` give the remainder.  The determinant
of a map that agrees with `S` on the quotients is found from the remainders of the other values. -/
theorem det_comp_eq_det_mul (b : Basis ι ℂ V) {S Φ : V₁ × V₂ →ₗ[ℂ] V} (hS : Function.Bijective S)
    {ρ : V →ₗ[ℂ] V₂} (hρ : ∀ z, ρ (S z) = z.2) (hΦ : ∀ v, Φ (v, 0) = S (v, 0))
    (z : ι → V₁ × V₂) :
    b.det (Φ ∘ z) = LinearMap.det (ρ ∘ₗ Φ ∘ₗ .inr ℂ V₁ V₂) * b.det (S ∘ z) := by
  let e := LinearEquiv.ofBijective S hS
  have he : ∀ v, S (e.symm v) = v := e.apply_symm_apply
  have he' : ∀ z, e.symm (S z) = z := e.symm_apply_apply
  let H : End ℂ V₂ := ρ ∘ₗ Φ ∘ₗ .inr ℂ V₁ V₂
  let T : End ℂ (V₁ × V₂) := .inl ℂ V₁ V₂ ∘ₗ .fst ℂ V₁ V₂ ∘ₗ e.symm.toLinearMap ∘ₗ Φ ∘ₗ
    .inr ℂ V₁ V₂ ∘ₗ .snd ℂ V₁ V₂
  have hT : IsNilpotent T := ⟨2, LinearMap.ext fun z => by
    simp [T, pow_two, show Φ (0, 0) = 0 from map_zero Φ]⟩
  let E : End ℂ (V₁ × V₂) := (LinearMap.prodMap 1 H) ∘ₗ (1 + T)
  have hE : ∀ z, S (E z) = Φ z := fun z => by
    have h1 : E z = (z.1, 0) + e.symm (Φ (0, z.2)) := by
      refine Prod.ext ?_ ?_
      · simp [E, T]
      · have h2 : (e.symm (Φ (0, z.2))).2 = ρ (Φ (0, z.2)) := by rw [← hρ, he]
        simp [E, T, H, h2]
    rw [h1, map_add, he, ← hΦ, ← map_add]
    simp
  have hd : LinearMap.det E = LinearMap.det H := by
    rw [LinearMap.det_comp, LinearMap.det_prodMap, det_one_add_of_isNilpotent hT, map_one, one_mul,
      mul_one]
  have h3 : Φ ∘ z = (e.toLinearMap ∘ₗ E ∘ₗ e.symm.toLinearMap) ∘ (S ∘ z) := funext fun i => by
    change _ = S (E (e.symm (S (z i))))
    rw [he', hE]
    rfl
  rw [h3, b.det_comp, LinearMap.det_conj, hd]

omit [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ V₂] in
/-- The determinant of a triangular family of vectors. -/
theorem prod_det_sumElim {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (b₁ : Basis ι₁ ℂ V₁) (b₂ : Basis ι₂ ℂ V₂) (v : ι₁ → V₁) (l : ι₁ → V₂) (m : ι₂ → V₂) :
    (b₁.prod b₂).det (Sum.elim (fun i => (v i, l i)) fun i => (0, m i)) = b₁.det v * b₂.det m := by
  have h : (b₁.prod b₂).toMatrix (Sum.elim (fun i => (v i, l i)) fun i => (0, m i)) =
      Matrix.fromBlocks (b₁.toMatrix v) 0 (b₂.toMatrix l) (b₂.toMatrix m) := by
    ext i k
    rcases i with i | i <;> rcases k with k | k <;> simp [Basis.toMatrix_apply]
  rw [Basis.det_apply, h, Matrix.det_fromBlocks_zero₁₂, Basis.det_apply, Basis.det_apply]

/-- The determinant of a sum of two-sided multiplications. -/
theorem det_mul_add_mul_mul {A B N : Matrix (Fin 2) (Fin 2) ℂ} (hN : N.trace = 0) (h : N * N = 1)
    {f : End ℂ (Matrix (Fin 2) (Fin 2) ℂ)} (hf : ∀ M, f M = A * M + B * M * N) :
    LinearMap.det f = (A + B).det * (A - B).det := by
  let e : Matrix (Fin 2) (Fin 2) ℂ ≃ₗ[ℂ] Fin 4 → ℂ :=
    { toFun := fun M => ![M 0 0, M 0 1, M 1 0, M 1 1]
      map_add' := fun M N => by ext i; fin_cases i <;> rfl
      map_smul' := fun a M => by ext i; fin_cases i <;> rfl
      invFun := fun v => !![v 0, v 1; v 2, v 3]
      left_inv := fun M => by ext i j; fin_cases i <;> fin_cases j <;> rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl }
  have h2 : N 1 1 = -N 0 0 := by
    rw [Matrix.trace_fin_two] at hN
    linear_combination hN
  have h3 : N 0 0 ^ 2 + N 0 1 * N 1 0 = 1 := by
    have := congrFun (congrFun h 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at this
    linear_combination this
  have h4 : e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap = Matrix.toLin'
      !![A 0 0 + B 0 0 * N 0 0, B 0 0 * N 1 0, A 0 1 + B 0 1 * N 0 0, B 0 1 * N 1 0;
        B 0 0 * N 0 1, A 0 0 - B 0 0 * N 0 0, B 0 1 * N 0 1, A 0 1 - B 0 1 * N 0 0;
        A 1 0 + B 1 0 * N 0 0, B 1 0 * N 1 0, A 1 1 + B 1 1 * N 0 0, B 1 1 * N 1 0;
        B 1 0 * N 0 1, A 1 0 - B 1 0 * N 0 0, B 1 1 * N 0 1, A 1 1 - B 1 1 * N 0 0] := by
    refine LinearMap.ext fun v => funext fun i => ?_
    change e (f !![v 0, v 1; v 2, v 3]) i = _
    rw [hf]
    fin_cases i <;> simp [e, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, h2] <;> ring
  rw [← LinearMap.det_conj f e, h4, LinearMap.det_toLin', Matrix.det_fin_two, Matrix.det_fin_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  linear_combination (2 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (B 0 0 * B 1 1 - B 0 1 * B 1 0) +
    (B 0 0 * B 1 1 - B 0 1 * B 1 0) ^ 2 * (N 0 0 ^ 2 + N 0 1 * N 1 0 + 1) -
      (A 0 0 * B 1 1 + B 0 0 * A 1 1 - A 0 1 * B 1 0 - B 0 1 * A 1 0) ^ 2) * h3

/-- The determinant of a multiplication on the left. -/
theorem det_mulLeft (A : Matrix (Fin 2) (Fin 2) ℂ) :
    LinearMap.det (LinearMap.mulLeft ℂ A) = A.det ^ 2 := by
  rw [det_mul_add_mul_mul (A := A) (B := 0) (N := !![1, 0; 0, -1]) (by simp)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) fun M => by simp]
  simp [sq]

end FurtherProofs.SeidelSmith
