import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Irreducible representations of the braid group on three strands in dimensions two and three

Let `A`, `B` be invertible complex square matrices of positive size with `A B A = B A B` that
preserve no subspaces in common but zero and the whole space
(`JonesRep.TubaWenzl.IsIrreducibleBraidPair`): the images of the two Artin generators in an
irreducible representation. Only scalar matrices commute with both
(`JonesRep.TubaWenzl.IsIrreducibleBraidPair.commutant`), and in dimension at least two they have no
common eigenvector (`JonesRep.TubaWenzl.IsIrreducibleBraidPair.eigenvector`). Following the trace
computations of Tuba and Wenzl for such representations of dimension two and three:

* the half twist `Δ = A B A` exchanges `A` and `B`, and `Δ² = (A B)³` is a scalar `c`;
* in dimension three, `A B` and `Δ` have no common eigenvector, so by a dimension count neither
  satisfies a quadratic equation: `tr (A B) = 0`, `(tr Δ)² = c` and `c³ = (det B)⁶`
  (`trace_mul`, `exists_trace_half_sq`);
* in dimension three, for unitary `A`, `B` with `tr A ≠ 0`: `tr (A B⁻¹) = |tr A|² - 1`
  (`trace_mul_star`; the sign of `tr Δ = -det B` comes out of `tr (A² B²) = c · conj (tr A²)`),
  and `tr (A³ B⁻³)` is a polynomial in `tr A`, `det A` and their conjugates
  (`trace_pow_three_mul_star_pow_three`);
* in dimension two, `tr (A B) = det B` and, for unitary `B`, `det B · tr (A B⁻¹) = (tr A)² - det B`
  (`trace_mul_of_card_two`, `det_mul_trace_mul_star_of_card_two`).

Unitary matrices of positive size that satisfy the braid relation and commute only with scalar
matrices form an irreducible pair (`isIrreducibleBraidPair_of_commutant`).
The last three statements are the traces in the form in which they are used for the cabled
generators of the path model, `A` diagonal with entries of absolute value one:
`trace_diagonal_mul_star`, `trace_diagonal_pow_three_mul_star_pow_three` and
`trace_diagonal_mul_star_of_card_two`.

The Cayley–Hamilton identity is used in the forms `adj M = M² - (tr M) M + tr (adj M)` for
`3 × 3` matrices (`adjugate_eq`) and `M² = (tr M) M - det M` for `2 × 2` matrices
(`mul_self_of_card_two`).
-/

namespace JonesRep.TubaWenzl

open Matrix

section Adjugate

variable {R : Type*} [CommRing R]

/-- The adjugate of a `3 × 3` matrix `M` is `M * M - M.trace • M + (adjugate M).trace • 1`. -/
theorem adjugate_fin_three_eq (M : Matrix (Fin 3) (Fin 3) R) :
    adjugate M = M * M - M.trace • M + (adjugate M).trace • (1 : Matrix (Fin 3) (Fin 3) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjugate_fin_three, Matrix.mul_apply, Fin.sum_univ_three, Matrix.trace] <;> ring

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The adjugate of a matrix `M` of size three is `M * M - M.trace • M + (adjugate M).trace • 1`. -/
theorem adjugate_eq (hn : Fintype.card n = 3) (M : Matrix n n R) :
    adjugate M = M * M - M.trace • M + (adjugate M).trace • (1 : Matrix n n R) := by
  let e : n ≃ Fin 3 := Fintype.equivFinOfCardEq hn
  have htr : ∀ X : Matrix n n R, (X.submatrix e.symm e.symm).trace = X.trace := by
    intro X
    simp only [Matrix.trace, diag_apply, submatrix_apply]
    exact Equiv.sum_comp e.symm fun i => X i i
  have h := adjugate_fin_three_eq (M.submatrix e.symm e.symm)
  have hadj : adjugate (M.submatrix e.symm e.symm) = (adjugate M).submatrix e.symm e.symm :=
    (adjugate_submatrix_equiv_self e.symm M).symm ▸ rfl
  rw [hadj, htr, htr, submatrix_mul_equiv] at h
  ext i j
  have h' := congrFun (congrFun h (e i)) (e j)
  simpa [Matrix.one_apply] using h'

/-- The Cayley–Hamilton identity of a `3 × 3` matrix, with the second coefficient written as the
trace of the adjugate. -/
theorem mul_mul_self (hn : Fintype.card n = 3) (M : Matrix n n R) :
    M * M * M = M.trace • (M * M) - (adjugate M).trace • M + det M • (1 : Matrix n n R) := by
  have h := mul_adjugate M
  rw [adjugate_eq hn M, mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← mul_assoc] at h
  rw [← h]
  abel

/-- `tr (M²) = (tr M)² - 2 tr (adj M)` for a `3 × 3` matrix. -/
theorem trace_mul_self (hn : Fintype.card n = 3) (M : Matrix n n R) :
    (M * M).trace = M.trace ^ 2 - 2 * (adjugate M).trace := by
  have h := congrArg Matrix.trace (adjugate_eq hn M)
  rw [trace_add, trace_sub, trace_smul, trace_smul, trace_one, hn] at h
  simp only [smul_eq_mul] at h
  push_cast at h
  linear_combination -h

/-- A matrix with `M² = (a₁ + a₂) M - a₁ a₂` is annihilated by `(X - a₁) (X - a₂)`. -/
theorem sub_smul_mul_sub_smul {M : Matrix n n R} {a₁ a₂ : R}
    (h : M * M = (a₁ + a₂) • M - (a₁ * a₂) • (1 : Matrix n n R)) :
    (M - a₁ • (1 : Matrix n n R)) * (M - a₂ • (1 : Matrix n n R)) = 0 := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]
  module

/-- The Cayley–Hamilton identity of a `2 × 2` matrix. -/
theorem mul_self_of_card_two [Nontrivial R] (hn : Fintype.card n = 2) (M : Matrix n n R) :
    M * M = M.trace • M - M.det • (1 : Matrix n n R) := by
  have h := M.aeval_self_charpoly
  rw [M.charpoly_of_card_eq_two hn] at h
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
  calc M * M = M ^ 2 - M.trace • M + M.det • (1 : Matrix n n R) +
        (M.trace • M - M.det • (1 : Matrix n n R)) := by rw [pow_two]; abel
    _ = M.trace • M - M.det • (1 : Matrix n n R) := by rw [h, zero_add]

end Adjugate

section Eigenvector

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- If the product of two `3 × 3` matrices vanishes, the dimensions of their kernels add up to at
least `3`. -/
theorem three_le_finrank_ker_add (hn : Fintype.card n = 3) {P Q : Matrix n n K}
    (h : P * Q = 0) :
    3 ≤ Module.finrank K (LinearMap.ker P.mulVecLin) +
      Module.finrank K (LinearMap.ker Q.mulVecLin) := by
  have h1 : LinearMap.range Q.mulVecLin ≤ LinearMap.ker P.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, h, zero_mulVec]
  have h2 := Submodule.finrank_mono h1
  have h3 := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, hn] at h3
  omega

/-- Two `3 × 3` matrices that each satisfy a split quadratic equation have a common
eigenvector. -/
theorem exists_common_eigenvector (hn : Fintype.card n = 3) {X Y : Matrix n n K}
    {a₁ a₂ b₁ b₂ : K} (hX : (X - a₁ • (1 : Matrix n n K)) * (X - a₂ • (1 : Matrix n n K)) = 0)
    (hY : (Y - b₁ • (1 : Matrix n n K)) * (Y - b₂ • (1 : Matrix n n K)) = 0) :
    ∃ v : n → K, v ≠ 0 ∧ (∃ a : K, X *ᵥ v = a • v) ∧ ∃ b : K, Y *ᵥ v = b • v := by
  have key : ∀ {Z : Matrix n n K} {c₁ c₂ : K},
      (Z - c₁ • (1 : Matrix n n K)) * (Z - c₂ • (1 : Matrix n n K)) = 0 →
      ∃ c : K, 2 ≤ Module.finrank K (LinearMap.ker (Z - c • (1 : Matrix n n K)).mulVecLin) := by
    intro Z c₁ c₂ hZ
    have h := three_le_finrank_ker_add hn hZ
    by_cases h1 : 2 ≤ Module.finrank K (LinearMap.ker (Z - c₁ • (1 : Matrix n n K)).mulVecLin)
    · exact ⟨c₁, h1⟩
    · exact ⟨c₂, by omega⟩
  obtain ⟨a, ha⟩ := key hX
  obtain ⟨b, hb⟩ := key hY
  set S := LinearMap.ker (X - a • (1 : Matrix n n K)).mulVecLin
  set T := LinearMap.ker (Y - b • (1 : Matrix n n K)).mulVecLin
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq S T
  have h2 : Module.finrank K (S ⊔ T : Submodule K (n → K)) ≤ 3 := by
    have := Submodule.finrank_le (S ⊔ T)
    rwa [Module.finrank_fintype_fun_eq_card, hn] at this
  have h3 : (S ⊓ T : Submodule K (n → K)) ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at h1
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  have hmem : ∀ {Z : Matrix n n K} {c : K},
      v ∈ LinearMap.ker (Z - c • (1 : Matrix n n K)).mulVecLin → Z *ᵥ v = c • v := by
    intro Z c hZ
    rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
      at hZ
    exact hZ
  exact ⟨v, hv0, ⟨a, hmem hv.1⟩, ⟨b, hmem hv.2⟩⟩

end Eigenvector

section Braid

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrices that are conjugate by an invertible matrix have the same trace. -/
theorem trace_eq_of_mul_eq_mul {K : Type*} [Field K] {D X Y : Matrix n n K} (hD : D.det ≠ 0)
    (h : D * X = Y * D) : X.trace = Y.trace := by
  calc X.trace = (D⁻¹ * (D * X)).trace := by
        rw [← mul_assoc, nonsing_inv_mul _ hD.isUnit, one_mul]
    _ = (Y * D * D⁻¹).trace := by rw [h, trace_mul_comm]
    _ = Y.trace := by rw [mul_assoc, mul_nonsing_inv _ hD.isUnit, mul_one]

/-- A pair of invertible complex square matrices of positive size that satisfies the braid relation
and preserves no subspace in common but zero and the whole space: the images of the two generators
in an irreducible representation of the braid group on three strands. -/
structure IsIrreducibleBraidPair (A B : Matrix n n ℂ) : Prop where
  /-- The size is positive. -/
  nonempty : Nonempty n
  /-- The braid relation. -/
  braid : A * B * A = B * A * B
  /-- The first matrix is invertible. -/
  det_left : A.det ≠ 0
  /-- The second matrix is invertible. -/
  det_right : B.det ≠ 0
  /-- A subspace that both matrices preserve is zero or the whole space. -/
  eq_bot_or_eq_top : ∀ S : Submodule ℂ (n → ℂ), (∀ v ∈ S, A *ᵥ v ∈ S) → (∀ v ∈ S, B *ᵥ v ∈ S) →
    S = ⊥ ∨ S = ⊤

namespace IsIrreducibleBraidPair

variable {A B : Matrix n n ℂ}

/-- Every matrix that commutes with both matrices is a scalar: it has an eigenspace, which both
matrices preserve. -/
theorem commutant (h : IsIrreducibleBraidPair A B) (M : Matrix n n ℂ) (hA : M * A = A * M)
    (hB : M * B = B * M) : ∃ c : ℂ, M = c • (1 : Matrix n n ℂ) := by
  have := h.nonempty
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue M.mulVecLin
  have key : ∀ {X : Matrix n n ℂ}, M * X = X * M →
      ∀ v ∈ Module.End.eigenspace M.mulVecLin c, X *ᵥ v ∈ Module.End.eigenspace M.mulVecLin c := by
    intro X hX v hv
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply] at hv ⊢
    rw [mulVec_mulVec, hX, ← mulVec_mulVec, hv, mulVec_smul]
  have htop := (h.eq_bot_or_eq_top _ (key hA) (key hB)).resolve_left hc
  refine ⟨c, ext_of_mulVec_single fun i => ?_⟩
  have hi : Pi.single i 1 ∈ Module.End.eigenspace M.mulVecLin c := htop ▸ Submodule.mem_top
  rw [smul_mulVec, one_mulVec]
  exact Module.End.mem_eigenspace_iff.1 hi

/-- In dimension at least two the matrices have no common eigenvector: they would preserve the line
through it. -/
theorem eigenvector (h : IsIrreducibleBraidPair A B) (hn : 2 ≤ Fintype.card n) {v : n → ℂ}
    (hv : v ≠ 0) {a b : ℂ} (hA : A *ᵥ v = a • v) : B *ᵥ v ≠ b • v := by
  intro hB
  have key : ∀ {X : Matrix n n ℂ} {x : ℂ}, X *ᵥ v = x • v →
      ∀ w ∈ Submodule.span ℂ {v}, X *ᵥ w ∈ Submodule.span ℂ {v} := by
    intro X x hX w hw
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [mulVec_smul, hX]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  rcases h.eq_bot_or_eq_top _ (key hA) (key hB) with h1 | h1
  · exact hv (Submodule.span_singleton_eq_bot.1 h1)
  · have h2 := finrank_span_singleton (K := ℂ) hv
    rw [h1, finrank_top, Module.finrank_fintype_fun_eq_card] at h2
    omega

/-- The half twist `A B A` carries `A` to `B`. -/
theorem half_mul_left (h : IsIrreducibleBraidPair A B) : A * B * A * A = B * (A * B * A) := by
  rw [← mul_assoc, ← mul_assoc, ← h.braid]

/-- The half twist `A B A` carries `B` to `A`. -/
theorem half_mul_right (h : IsIrreducibleBraidPair A B) : A * B * A * B = A * (A * B * A) := by
  rw [mul_assoc (A * B) A B, mul_assoc A B (A * B), ← mul_assoc B A B, ← h.braid]

/-- The cube of `A B` is the square of the half twist. -/
theorem mul_cube (h : IsIrreducibleBraidPair A B) :
    A * B * (A * B) * (A * B) = A * B * A * (A * B * A) := by
  rw [mul_assoc (A * B) A (A * B * A), ← h.half_mul_right]
  simp only [mul_assoc]

/-- For an irreducible braid pair `A`, `B`, the determinant of `A * B * A` is not zero. -/
theorem det_half_ne_zero (h : IsIrreducibleBraidPair A B) : (A * B * A).det ≠ 0 := by
  rw [det_mul, det_mul]
  exact mul_ne_zero (mul_ne_zero h.det_left h.det_right) h.det_left

/-- The two matrices have the same determinant. -/
theorem det_eq (h : IsIrreducibleBraidPair A B) : A.det = B.det := by
  have h1 := congrArg det h.half_mul_left
  rw [det_mul, det_mul (B) (A * B * A), mul_comm] at h1
  exact mul_right_cancel₀ h.det_half_ne_zero h1

/-- The square of the half twist is a nonzero scalar. -/
theorem exists_half_sq (h : IsIrreducibleBraidPair A B) :
    ∃ c : ℂ, c ≠ 0 ∧ A * B * A * (A * B * A) = c • (1 : Matrix n n ℂ) := by
  have := h.nonempty
  obtain ⟨c, hc⟩ := h.commutant (A * B * A * (A * B * A))
    (by rw [mul_assoc, h.half_mul_left, ← mul_assoc, h.half_mul_right, mul_assoc])
    (by rw [mul_assoc, h.half_mul_right, ← mul_assoc, h.half_mul_left, mul_assoc])
  refine ⟨c, ?_, hc⟩
  rintro rfl
  rw [zero_smul] at hc
  have h1 := congrArg det hc
  rw [det_mul, det_zero] at h1
  exact h.det_half_ne_zero (mul_self_eq_zero.1 h1)

/-- The two matrices have the same trace. -/
theorem trace_eq (h : IsIrreducibleBraidPair A B) : A.trace = B.trace :=
  trace_eq_of_mul_eq_mul h.det_half_ne_zero h.half_mul_left

/-- In dimension at least two `A B` and the half twist `A B A` have no common eigenvector. -/
theorem mulVec_half_ne (h : IsIrreducibleBraidPair A B) (hn : 2 ≤ Fintype.card n) {v : n → ℂ}
    (hv : v ≠ 0) {μ δ : ℂ} (hμ : (A * B) *ᵥ v = μ • v) : (A * B * A) *ᵥ v ≠ δ • v := by
  intro hδ
  have hAB : (A * B).det ≠ 0 := by
    rw [det_mul]; exact mul_ne_zero h.det_left h.det_right
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hμ
    exact hv (eq_zero_of_mulVec_eq_zero hAB hμ)
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hδ
    exact hv (eq_zero_of_mulVec_eq_zero h.det_half_ne_zero hδ)
  have hA : A *ᵥ v = (δ / μ) • v := by
    have h0 : (A * B) *ᵥ (A *ᵥ v - (δ / μ) • v) = 0 := by
      rw [mulVec_sub, mulVec_mulVec, hδ, mulVec_smul, hμ, smul_smul, div_mul_cancel₀ _ hμ0,
        sub_self]
    exact sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero hAB h0)
  have hB : B *ᵥ v = (μ * μ / δ) • v := by
    have h0 : A *ᵥ (B *ᵥ v - (μ * μ / δ) • v) = 0 := by
      rw [mulVec_sub, mulVec_mulVec, hμ, mulVec_smul, hA, smul_smul, sub_eq_zero]
      congr 1
      field_simp
    exact sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero h.det_left h0)
  exact h.eigenvector hn hv hA hB

/-- The two matrices of an irreducible pair of size at least two are different. -/
theorem ne (h : IsIrreducibleBraidPair A B) (hn : 2 ≤ Fintype.card n) : A ≠ B := by
  intro hAB
  obtain ⟨a, ha⟩ := h.commutant A rfl (by rw [hAB])
  obtain ⟨i⟩ := h.nonempty
  refine h.eigenvector hn (v := Pi.single i 1) (a := a) (b := a) ?_ ?_ ?_
  · intro h0
    have := congrFun h0 i
    simp at this
  · rw [ha, smul_mulVec, one_mulVec]
  · rw [← hAB, ha, smul_mulVec, one_mulVec]

/-- In dimension at least two the half twist is not a scalar matrix. -/
theorem half_ne_smul (h : IsIrreducibleBraidPair A B) (hn : 2 ≤ Fintype.card n) (δ : ℂ) :
    A * B * A ≠ δ • (1 : Matrix n n ℂ) := by
  have := h.nonempty
  intro hδ
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    have h1 := h.det_half_ne_zero
    rw [hδ, zero_smul, det_zero] at h1
    exact h1 rfl
  refine h.ne hn ?_
  have h1 := h.half_mul_left
  rw [hδ, smul_mul_assoc, one_mul, mul_smul_comm, mul_one] at h1
  exact smul_right_injective _ hδ0 h1

/-- A matrix that satisfies a split quadratic equation cannot be `A B`. -/
theorem mul_mul_ne (h : IsIrreducibleBraidPair A B) (hn : Fintype.card n = 3) (a₁ a₂ : ℂ) :
    A * B * (A * B) ≠ (a₁ + a₂) • (A * B) - (a₁ * a₂) • (1 : Matrix n n ℂ) := by
  intro hq
  obtain ⟨c, -, hc⟩ := h.exists_half_sq
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self c
  have hY : (A * B * A - d • (1 : Matrix n n ℂ)) * (A * B * A - (-d) • (1 : Matrix n n ℂ)) = 0 := by
    apply sub_smul_mul_sub_smul
    rw [hc, hd]
    module
  obtain ⟨v, hv, ⟨μ, hμ⟩, δ, hδ⟩ := exists_common_eigenvector hn (sub_smul_mul_sub_smul hq) hY
  exact h.mulVec_half_ne (by omega) hv hμ hδ

/-- In an irreducible pair of `3 × 3` matrices the product `A B` has trace zero. -/
theorem trace_mul (h : IsIrreducibleBraidPair A B) (hn : Fintype.card n = 3) :
    (A * B).trace = 0 := by
  by_contra ht
  obtain ⟨c, -, hc⟩ := h.exists_half_sq
  have hCH := mul_mul_self hn (A * B)
  rw [h.mul_cube, hc] at hCH
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_eq_mul_self
    (((adjugate (A * B)).trace / (A * B).trace) ^ 2 +
      4 * ((c - det (A * B)) / (A * B).trace))
  refine h.mul_mul_ne hn (((adjugate (A * B)).trace / (A * B).trace + w) / 2)
    (((adjugate (A * B)).trace / (A * B).trace - w) / 2) ?_
  have h1 : ((adjugate (A * B)).trace / (A * B).trace + w) / 2 *
      (((adjugate (A * B)).trace / (A * B).trace - w) / 2) =
      -((c - det (A * B)) / (A * B).trace) := by
    linear_combination hw / 4
  have h2 : ((adjugate (A * B)).trace / (A * B).trace + w) / 2 +
      ((adjugate (A * B)).trace / (A * B).trace - w) / 2 =
      (adjugate (A * B)).trace / (A * B).trace := by ring
  rw [h1, h2]
  have h3 : (A * B).trace • (A * B * (A * B)) =
      (adjugate (A * B)).trace • (A * B) + (c - det (A * B)) • (1 : Matrix n n ℂ) := by
    rw [sub_smul, hCH]
    abel
  calc A * B * (A * B) = ((A * B).trace)⁻¹ • ((A * B).trace • (A * B * (A * B))) := by
        rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
    _ = _ := by
        rw [h3, smul_add, smul_smul, smul_smul, neg_smul, sub_neg_eq_add, div_eq_inv_mul,
          div_eq_inv_mul]

/-- The square of the half twist is a nonzero scalar `c`, the trace of the half twist is a
square root of `c`, and `c³ = (det B)⁶`. -/
theorem exists_trace_half_sq (h : IsIrreducibleBraidPair A B) (hn : Fintype.card n = 3) :
    ∃ c : ℂ, c ≠ 0 ∧ A * B * A * (A * B * A) = c • (1 : Matrix n n ℂ) ∧
      (A * B * A).trace ^ 2 = c ∧ c ^ 3 = B.det ^ 6 := by
  obtain ⟨c, hc0, hc⟩ := h.exists_half_sq
  have hdet : det (A * B * A) ^ 2 = c ^ 3 := by
    have h1 := congrArg det hc
    rw [det_mul, det_smul, det_one, hn, mul_one] at h1
    rw [sq, h1]
  have hCH := mul_mul_self hn (A * B * A)
  rw [hc, smul_mul_assoc, one_mul] at hCH
  have h1 : (c + (adjugate (A * B * A)).trace) • (A * B * A) =
      ((A * B * A).trace * c + det (A * B * A)) • (1 : Matrix n n ℂ) := by
    rw [add_smul, hCH]
    module
  by_cases hce : c + (adjugate (A * B * A)).trace = 0
  · rw [hce, zero_smul] at h1
    obtain ⟨i⟩ := h.nonempty
    have h2 := congrFun (congrFun h1 i) i
    simp only [Matrix.zero_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h2
    refine ⟨c, hc0, hc, ?_, ?_⟩
    · have h3 : det (A * B * A) = -((A * B * A).trace * c) := by linear_combination -h2
      rw [h3] at hdet
      have h4 : c ^ 2 * ((A * B * A).trace ^ 2 - c) = 0 := by linear_combination hdet
      rcases mul_eq_zero.1 h4 with h5 | h5
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h5) hc0
      · exact sub_eq_zero.1 h5
    · rw [← hdet, det_mul, det_mul, h.det_eq]
      ring
  · exfalso
    refine h.half_ne_smul (by omega) (((A * B * A).trace * c + det (A * B * A)) /
      (c + (adjugate (A * B * A)).trace)) ?_
    calc A * B * A = (c + (adjugate (A * B * A)).trace)⁻¹ •
          ((c + (adjugate (A * B * A)).trace) • (A * B * A)) := by
          rw [smul_smul, inv_mul_cancel₀ hce, one_smul]
      _ = _ := by rw [h1, smul_smul, div_eq_inv_mul]

/-- In an irreducible pair of `2 × 2` matrices the product `A B` has trace `det B`. -/
theorem trace_mul_of_card_two (h : IsIrreducibleBraidPair A B) (hn : Fintype.card n = 2) :
    (A * B).trace = B.det := by
  have hne := h.nonempty
  have i : n := hne.some
  have hscal : ∀ {x : ℂ}, x • (1 : Matrix n n ℂ) = 0 → x = 0 := fun {x} hx => by
    have := congrFun (congrFun hx i) i
    simpa using this
  obtain ⟨c, -, hc⟩ := h.exists_half_sq
  -- the half twist has trace zero, so its square is `-det`
  have hΔ := mul_self_of_card_two hn (A * B * A)
  rw [hc] at hΔ
  have htr : (A * B * A).trace = 0 := by
    by_contra ht
    refine h.half_ne_smul hn.ge ((c + (A * B * A).det) / (A * B * A).trace) ?_
    have h3 : (A * B * A).trace • (A * B * A) = (c + (A * B * A).det) • (1 : Matrix n n ℂ) := by
      rw [add_smul, hΔ]
      abel
    calc A * B * A = ((A * B * A).trace)⁻¹ • ((A * B * A).trace • (A * B * A)) := by
          rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      _ = _ := by rw [h3, smul_smul, div_eq_inv_mul]
  have hcdet : c = -B.det ^ 3 := by
    rw [htr, zero_smul, zero_sub, ← neg_smul] at hΔ
    have h4 : c + (A * B * A).det = 0 := hscal (by rw [add_smul, hΔ, neg_smul, neg_add_cancel])
    rw [det_mul, det_mul, h.det_eq] at h4
    linear_combination h4
  -- the cube of `A B` is the scalar `c`, and `A B` is not a scalar
  have hM := mul_self_of_card_two hn (A * B)
  have hM3 : A * B * (A * B) * (A * B) =
      ((A * B).trace ^ 2 - (A * B).det) • (A * B) -
        ((A * B).trace * (A * B).det) • (1 : Matrix n n ℂ) := by
    rw [hM, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hM]
    module
  rw [h.mul_cube, hc] at hM3
  have h5 : ((A * B).trace ^ 2 - (A * B).det) • (A * B) =
      (c + (A * B).trace * (A * B).det) • (1 : Matrix n n ℂ) := by
    rw [add_smul, hM3]
    abel
  have h6 : (A * B).trace ^ 2 - (A * B).det = 0 := by
    by_contra h0
    have hAB : A * B = ((c + (A * B).trace * (A * B).det) /
        ((A * B).trace ^ 2 - (A * B).det)) • (1 : Matrix n n ℂ) := by
      calc A * B = ((A * B).trace ^ 2 - (A * B).det)⁻¹ •
            (((A * B).trace ^ 2 - (A * B).det) • (A * B)) := by
            rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
        _ = _ := by rw [h5, smul_smul, div_eq_inv_mul]
    set μ : ℂ := (c + (A * B).trace * (A * B).det) / ((A * B).trace ^ 2 - (A * B).det)
    have hμ : μ ≠ 0 := by
      rintro hμ0
      have h7 : (A * B).det ≠ 0 := by
        rw [det_mul]
        exact mul_ne_zero h.det_left h.det_right
      rw [hAB, hμ0, zero_smul, det_zero] at h7
      exact h7 rfl
    have h8 := h.half_mul_left
    rw [hAB, smul_mul_assoc, one_mul, smul_mul_assoc, mul_smul_comm] at h8
    have h9 : A * A = B * A := smul_right_injective _ hμ h8
    refine h.ne hn.ge ?_
    calc A = A * A * A⁻¹ := by rw [mul_assoc, mul_nonsing_inv _ h.det_left.isUnit, mul_one]
      _ = B * A * A⁻¹ := by rw [h9]
      _ = B := by rw [mul_assoc, mul_nonsing_inv _ h.det_left.isUnit, mul_one]
  rw [h6, zero_smul] at h5
  have h10 := hscal h5.symm
  rw [hcdet, det_mul, h.det_eq] at h10
  have hd := h.det_right
  have h11 : B.det ^ 2 * ((A * B).trace - B.det) = 0 := by linear_combination h10
  exact sub_eq_zero.1 ((mul_eq_zero.1 h11).resolve_left (pow_ne_zero 2 hd))

end IsIrreducibleBraidPair

end Braid

section Unitary

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The adjugate of a unitary matrix is its determinant times its conjugate transpose. -/
theorem adjugate_eq_smul_star {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    adjugate U = U.det • star U := by
  have h2 : star U * U = 1 := mem_unitaryGroup_iff'.1 hU
  calc adjugate U = star U * (U * adjugate U) := by rw [← mul_assoc, h2, one_mul]
    _ = U.det • star U := by rw [mul_adjugate, mul_smul_comm, mul_one]

/-- The determinant of a unitary matrix has absolute value one. -/
theorem det_mul_star_det {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    U.det * star U.det = 1 := by
  have h := congrArg det (mem_unitaryGroup_iff.1 hU)
  rwa [det_mul, star_eq_conjTranspose, det_conjTranspose, det_one] at h

omit [DecidableEq n] in
/-- The trace of the conjugate transpose is the conjugate of the trace. -/
theorem trace_star (U : Matrix n n ℂ) : (star U).trace = star (U.trace) := by
  rw [star_eq_conjTranspose, trace_conjTranspose]

/-- The square of a unitary `3 × 3` matrix in terms of the matrix, its conjugate transpose, its
trace and its determinant. -/
theorem mul_self_of_mem_unitaryGroup (hn : Fintype.card n = 3)
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    U * U = U.trace • U - (U.det * star (U.trace)) • (1 : Matrix n n ℂ) + U.det • star U := by
  have h1 := adjugate_eq hn U
  rw [adjugate_eq_smul_star hU, trace_smul, trace_star, smul_eq_mul] at h1
  rw [h1]
  abel

/-- The cube of a unitary `3 × 3` matrix in terms of the matrix, its conjugate transpose, its
trace and its determinant. -/
theorem pow_three_of_mem_unitaryGroup (hn : Fintype.card n = 3) {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) :
    U ^ 3 = (U.trace ^ 2 - U.det * star U.trace) • U + (U.trace * U.det) • star U +
      (U.det * (1 - star U.trace * U.trace)) • (1 : Matrix n n ℂ) := by
  have h1 := mul_self_of_mem_unitaryGroup hn hU
  have h2 : U * star U = 1 := mem_unitaryGroup_iff.1 hU
  calc U ^ 3 = U * (U * U) := by rw [pow_succ, pow_two, mul_assoc]
    _ = U.trace • (U * U) - (U.det * star U.trace) • U + U.det • (1 : Matrix n n ℂ) := by
        rw [h1, mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_one, h2, ← h1]
    _ = _ := by
        rw [h1]
        module

namespace IsIrreducibleBraidPair

variable {A B : Matrix n n ℂ}

/-- `det B · tr (A B⁻¹) = tr (A B A) + det B · |tr A|²` for an irreducible pair of `3 × 3`
matrices with `B` unitary. -/
theorem det_mul_trace_mul_star (h : IsIrreducibleBraidPair A B) (hn : Fintype.card n = 3)
    (hB : B ∈ unitaryGroup n ℂ) :
    B.det * (A * star B).trace = (A * B * A).trace + B.det * (star (A.trace) * A.trace) := by
  have h1 := adjugate_eq hn B
  rw [adjugate_eq_smul_star hB, trace_smul, trace_star, smul_eq_mul, ← h.trace_eq] at h1
  have h2 := congrArg (fun X => (A * X).trace) h1
  simp only [mul_smul_comm, mul_add, mul_sub, mul_one, trace_add, trace_sub, trace_smul,
    smul_eq_mul] at h2
  have h3 : (A * (B * B)).trace = (A * B * A).trace := by
    rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← h.braid]
  rw [h3, h.trace_mul hn] at h2
  linear_combination h2

/-- For a unitary irreducible pair the trace of `A B⁻¹` is real. -/
theorem star_trace_mul_star (h : IsIrreducibleBraidPair A B) (hA : A ∈ unitaryGroup n ℂ)
    (hB : B ∈ unitaryGroup n ℂ) : star ((A * star B).trace) = (A * star B).trace := by
  have hA1 : star A * A = 1 := mem_unitaryGroup_iff'.1 hA
  have hB1 : B * star B = 1 := mem_unitaryGroup_iff.1 hB
  have h1 : A * B * A * star B = star A * (A * B * A) := by
    calc A * B * A * star B = star A * (A * (A * B * A)) * star B := by
          rw [← mul_assoc (star A), hA1, one_mul]
      _ = star A * (A * B * A) * (B * star B) := by
          rw [← h.half_mul_right]
          simp only [mul_assoc]
      _ = star A * (A * B * A) := by rw [hB1, mul_one]
  have h2 : A * B * A * (A * star B) = B * star A * (A * B * A) := by
    rw [← mul_assoc, h.half_mul_left, mul_assoc, h1, ← mul_assoc]
  rw [← trace_star, star_mul, star_star]
  exact (trace_eq_of_mul_eq_mul h.det_half_ne_zero h2).symm

/-- For a unitary irreducible pair of `3 × 3` matrices, `tr (A B A) = ε det B` and
`tr (A B⁻¹) = ε + |tr A|²` for a sign `ε`. -/
theorem exists_sign (h : IsIrreducibleBraidPair A B) (hn : Fintype.card n = 3)
    (hA : A ∈ unitaryGroup n ℂ) (hB : B ∈ unitaryGroup n ℂ) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ (A * B * A).trace = ε * B.det ∧
      (A * star B).trace = ε + star (A.trace) * A.trace := by
  obtain ⟨c, -, -, hτ, hc3⟩ := h.exists_trace_half_sq hn
  have hd := h.det_right
  have hX := h.det_mul_trace_mul_star hn hB
  have hreal := h.star_trace_mul_star hA hB
  set ε : ℂ := (A * B * A).trace / B.det with hε
  have h1 : (A * star B).trace = ε + star (A.trace) * A.trace := by
    rw [hε]
    field_simp
    linear_combination hX
  have h6 : ε ^ 6 = 1 := by
    rw [hε, div_pow, ← hc3, ← hτ, ← pow_mul]
    exact div_self (pow_ne_zero _ (by
      intro h0
      rw [h0] at hτ
      rw [← hτ] at hc3
      exact pow_ne_zero 6 hd (by rw [← hc3]; ring)))
  have hεreal : star ε = ε := by
    have h2 : ε = (A * star B).trace - star (A.trace) * A.trace := by rw [h1]; ring
    rw [h2, star_sub, hreal, star_mul, star_star, mul_comm]
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 hεreal
  have hr6 : r ^ 6 = 1 := by
    rw [hr] at h6
    exact_mod_cast h6
  have hr2 : (r - 1) * (r + 1) = 0 := by
    have h3 : (r ^ 2 - 1) * (r ^ 4 + r ^ 2 + 1) = 0 := by linear_combination hr6
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linear_combination h4
    · nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]
  refine ⟨ε, ?_, by rw [hε]; field_simp, h1⟩
  rcases mul_eq_zero.1 hr2 with h4 | h4
  · left
    rw [hr, show r = 1 by linarith]
    simp
  · right
    rw [hr, show r = -1 by linarith]
    simp

/-- `tr (A² B²) = (A B)³ · conj (tr A²)` for a unitary irreducible pair. -/
theorem trace_sq_mul_sq (h : IsIrreducibleBraidPair A B) (hA : A ∈ unitaryGroup n ℂ) {c : ℂ}
    (hc : A * B * A * (A * B * A) = c • (1 : Matrix n n ℂ)) :
    (A * A * (B * B)).trace = c * star ((A * A).trace) := by
  have hA1 : ∀ X : Matrix n n ℂ, star A * (A * X) = X := fun X => by
    rw [← mul_assoc, mem_unitaryGroup_iff'.1 hA, one_mul]
  have hA2 : ∀ X : Matrix n n ℂ, A * (star A * X) = X := fun X => by
    rw [← mul_assoc, mem_unitaryGroup_iff.1 hA, one_mul]
  have hMM : A * B * (A * B) = A * A * B * A := by
    calc A * B * (A * B) = A * (B * A * B) := by simp only [mul_assoc]
      _ = A * (A * B * A) := by rw [h.braid]
      _ = A * A * B * A := by simp only [mul_assoc]
  have hprod : A * A * (B * B) = A * B * (A * B) * (star A * star A) * (A * B) := by
    rw [hMM]
    simp only [mul_assoc, hA1, hA2]
  calc (A * A * (B * B)).trace
      = (A * B * (A * B * (A * B) * (star A * star A))).trace := by
        rw [hprod, trace_mul_comm]
    _ = (A * B * (A * B) * (A * B) * (star A * star A)).trace := by
        rw [← mul_assoc (A * B) (A * B * (A * B)), ← mul_assoc (A * B) (A * B) (A * B)]
    _ = c * star ((A * A).trace) := by
        rw [h.mul_cube, hc, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul, ← star_mul,
          trace_star]

/-- For a unitary irreducible pair of `3 × 3` matrices with nonzero trace,
`tr (A B⁻¹) = |tr A|² - 1`. -/
theorem trace_mul_star (h : IsIrreducibleBraidPair A B) (hn : Fintype.card n = 3)
    (hA : A ∈ unitaryGroup n ℂ) (hB : B ∈ unitaryGroup n ℂ) (ht : A.trace ≠ 0) :
    (A * star B).trace = star (A.trace) * A.trace - 1 := by
  obtain ⟨c, -, hc, hτ, -⟩ := h.exists_trace_half_sq hn
  obtain ⟨ε, hε, hτε, -⟩ := h.exists_sign hn hA hB
  have hreal := h.star_trace_mul_star hA hB
  have hu := det_mul_star_det hB
  have hc' : c = B.det ^ 2 := by
    rw [← hτ, hτε]
    rcases hε with rfl | rfl <;> ring
  -- the two squares
  have hAA := mul_self_of_mem_unitaryGroup hn hA
  have hBB := mul_self_of_mem_unitaryGroup hn hB
  rw [h.det_eq] at hAA
  rw [← h.trace_eq] at hBB
  have h1 := h.trace_sq_mul_sq hA hc
  rw [trace_mul_self hn, adjugate_eq_smul_star hA, trace_smul, trace_star, smul_eq_mul, h.det_eq]
    at h1
  have h2 : (star A * B).trace = (A * star B).trace := by
    rw [← hreal, ← trace_star, star_mul, star_star, trace_mul_comm]
  have h3 : (star A * star B).trace = 0 := by
    rw [← star_mul, trace_star, trace_mul_comm, h.trace_mul hn, star_zero]
  have h4 : (A * A * (B * B)).trace =
      -2 * A.trace ^ 2 * (B.det * star (A.trace)) + 2 * A.trace * B.det * (A * star B).trace +
        (B.det * star (A.trace)) ^ 2 := by
    rw [hAA, hBB]
    simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one, trace_add, trace_sub, trace_smul, smul_eq_mul, trace_one, trace_star, hn,
      h.trace_mul hn, h2, h3, ← h.trace_eq]
    push_cast
    ring
  rw [h4, hc', star_sub, star_pow, star_mul, star_mul, star_star] at h1
  simp only [star_ofNat] at h1
  have h5 : 2 * A.trace * B.det * ((A * star B).trace - (star (A.trace) * A.trace - 1)) = 0 := by
    linear_combination h1 - 2 * A.trace * B.det * hu
  have h6 : 2 * A.trace * B.det ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ht) h.det_right
  exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left h6)

/-- For a unitary irreducible pair of `3 × 3` matrices with nonzero trace, the trace of
`A³ B⁻³` in terms of `N = |tr A|²` and `w = (tr A)³ · conj (det A)`:
`tr (A³ B⁻³) = (N - 1) (N² + 5 N - 3 - 2 (w + conj w))`. -/
theorem trace_pow_three_mul_star_pow_three (h : IsIrreducibleBraidPair A B)
    (hn : Fintype.card n = 3) (hA : A ∈ unitaryGroup n ℂ) (hB : B ∈ unitaryGroup n ℂ)
    (ht : A.trace ≠ 0) :
    (A ^ 3 * star B ^ 3).trace = (star A.trace * A.trace - 1) *
      ((star A.trace * A.trace) ^ 2 + 5 * (star A.trace * A.trace) - 3 -
        2 * (A.trace ^ 3 * star A.det + star A.trace ^ 3 * A.det)) := by
  have hS : star B ∈ unitaryGroup n ℂ := Unitary.star_mem hB
  have hdet := det_mul_star_det hA
  have hSt : (star B).trace = star A.trace := by rw [trace_star, h.trace_eq]
  have hSd : (star B).det = star A.det := by
    rw [star_eq_conjTranspose, det_conjTranspose, h.det_eq]
  have hX := h.trace_mul_star hn hA hB ht
  have h0 := h.trace_mul hn
  have h1 : (star A * star B).trace = 0 := by
    rw [← star_mul, trace_star, trace_mul_comm, h0, star_zero]
  have h2 : (star A * B).trace = star A.trace * A.trace - 1 := by
    have h3 : star A * B = star (star B * A) := by rw [star_mul, star_star]
    rw [h3, trace_star, trace_mul_comm, hX, star_sub, star_mul, star_star, star_one, mul_comm]
  have hB3 := pow_three_of_mem_unitaryGroup hn hS
  simp only [hSt, hSd, star_star] at hB3
  rw [pow_three_of_mem_unitaryGroup hn hA, hB3]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, trace_add,
    trace_smul, smul_eq_mul, trace_one, hX, h0, h1, h2, trace_star, ← h.trace_eq, hn]
  push_cast
  linear_combination ((star A.trace * A.trace - 1) * (5 * (star A.trace * A.trace) - 3)) * hdet

/-- `det B · tr (A B⁻¹) = (tr A)² - det B` for an irreducible pair of `2 × 2` matrices with `B`
unitary. -/
theorem det_mul_trace_mul_star_of_card_two (h : IsIrreducibleBraidPair A B)
    (hn : Fintype.card n = 2) (hB : B ∈ unitaryGroup n ℂ) :
    B.det * (A * star B).trace = A.trace ^ 2 - B.det := by
  have h1 := congrArg (· * star B) (mul_self_of_card_two hn B)
  simp only [mul_assoc, mem_unitaryGroup_iff.1 hB, mul_one, sub_mul, smul_mul_assoc, one_mul]
    at h1
  have h2 : B.det • star B = B.trace • (1 : Matrix n n ℂ) - B :=
    eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 h1)
  have h3 := congrArg (fun X => (A * X).trace) h2
  simp only [mul_smul_comm, mul_sub, mul_one, trace_sub, trace_smul, smul_eq_mul] at h3
  rw [h.trace_mul_of_card_two hn, ← h.trace_eq] at h3
  linear_combination h3

end IsIrreducibleBraidPair

end Unitary

section Diagonal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The orthogonal projection onto a subspace that a unitary matrix preserves commutes with the
matrix. -/
theorem commute_starProjection {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    {S : Submodule ℂ (EuclideanSpace ℂ n)} (hS : ∀ v ∈ S, toEuclideanCLM (𝕜 := ℂ) U v ∈ S) :
    Commute S.starProjection (toEuclideanCLM (𝕜 := ℂ) U) := by
  set T := toEuclideanCLM (𝕜 := ℂ) U
  have hT : ∀ v, star T (T v) = v := fun v => by
    have h1 : star T * T = 1 := by
      rw [← map_star, ← map_mul, mem_unitaryGroup_iff'.1 hU, map_one]
    exact DFunLike.congr_fun h1 v
  have hinj : Function.Injective (T : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) :=
    Function.LeftInverse.injective hT
  have hmap : S.map (T : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) = S :=
    Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 hS)
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj S)).le
  rw [ContinuousLinearMap.IsIdempotentElem.commute_iff S.isIdempotentElem_starProjection,
    S.range_starProjection, S.ker_starProjection]
  refine ⟨hS, ContinuousLinearMap.orthogonal_mem_invtSubmodule fun v hv => ?_⟩
  rw [← hmap] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  show star T (T w) ∈ S
  rwa [hT]

/-- Unitary matrices of positive size that satisfy the braid relation and commute only with scalar
matrices form an irreducible pair: the orthogonal projection onto a subspace that both preserve
commutes with both. -/
theorem isIrreducibleBraidPair_of_commutant [Nonempty n] {A B : Matrix n n ℂ}
    (hA : A ∈ unitaryGroup n ℂ) (hB : B ∈ unitaryGroup n ℂ) (hbraid : A * B * A = B * A * B)
    (hirr : ∀ M : Matrix n n ℂ, M * A = A * M → M * B = B * M →
      ∃ c : ℂ, M = c • (1 : Matrix n n ℂ)) : IsIrreducibleBraidPair A B := by
  refine ⟨inferInstance, hbraid, det_ne_zero_of_left_inverse (mem_unitaryGroup_iff'.1 hA),
    det_ne_zero_of_left_inverse (mem_unitaryGroup_iff'.1 hB), fun S hSA hSB => ?_⟩
  let S' : Submodule ℂ (EuclideanSpace ℂ n) :=
    S.comap (WithLp.linearEquiv 2 ℂ (n → ℂ)).toLinearMap
  let e := toEuclideanCLM (𝕜 := ℂ) (n := n)
  obtain ⟨P, hP⟩ := EquivLike.surjective e S'.starProjection
  have key : ∀ {U : Matrix n n ℂ}, U ∈ unitaryGroup n ℂ → (∀ v ∈ S, U *ᵥ v ∈ S) →
      P * U = U * P := fun {U} hU hS => EquivLike.injective e (by
    rw [map_mul, map_mul, hP]
    exact commute_starProjection hU fun v hv => hS _ hv)
  obtain ⟨c, rfl⟩ := hirr P (key hA hSA) (key hB hSB)
  have hS' : ∀ v : n → ℂ, v ∈ S ↔ c • v = v := fun v => by
    refine (Submodule.starProjection_eq_self_iff (K := S') (v := WithLp.toLp 2 v)).symm.trans ?_
    rw [← hP, toEuclideanCLM_toLp, smul_mulVec, one_mulVec]
    exact (WithLp.toLp_injective 2).eq_iff
  refine or_iff_not_imp_left.2 fun hS => ?_
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  obtain rfl : c = 1 := smul_left_injective ℂ hv0 (((hS' v).1 hv).trans (one_smul ℂ v).symm)
  exact Submodule.eq_top_iff'.2 fun w => (hS' w).2 (one_smul ℂ w)

/-- A diagonal matrix with entries of absolute value one is unitary. -/
theorem diagonal_mem_unitaryGroup {a : n → ℂ} (ha : ∀ i, a i * star (a i) = 1) :
    diagonal a ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  exact ha i

variable {a : n → ℂ} {B : Matrix n n ℂ}

/-- Let `A` be a diagonal `3 × 3` matrix with entries `a i` of absolute value one whose sum is
not zero, and `B` a unitary matrix with `A B A = B A B` such that only the scalar matrices commute
with `A` and `B`. Then `tr (A B⁻¹) = |∑ a i|² - 1`. -/
theorem trace_diagonal_mul_star (hn : Fintype.card n = 3) (ha : ∀ i, a i * star (a i) = 1)
    (hB : B * star B = 1) (hbraid : diagonal a * B * diagonal a = B * diagonal a * B)
    (hirr : ∀ M : Matrix n n ℂ, M * diagonal a = diagonal a * M → M * B = B * M →
      ∃ c : ℂ, M = c • (1 : Matrix n n ℂ))
    (hsum : ∑ i, a i ≠ 0) :
    (diagonal a * star B).trace = (∑ i, a i) * (∑ i, star (a i)) - 1 := by
  have hA := diagonal_mem_unitaryGroup ha
  have hB' : B ∈ unitaryGroup n ℂ := mem_unitaryGroup_iff.2 hB
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  have h := isIrreducibleBraidPair_of_commutant hA hB' hbraid hirr
  rw [h.trace_mul_star hn hA hB' (by rwa [trace_diagonal]), trace_diagonal, star_sum, mul_comm]

/-- In the situation of `trace_diagonal_mul_star`, with `N = |∑ a i|²` and
`w = (∑ a i)³ · conj (∏ a i)`: `tr (A³ B⁻³) = (N - 1) (N² + 5 N - 3 - 2 (w + conj w))`. -/
theorem trace_diagonal_pow_three_mul_star_pow_three (hn : Fintype.card n = 3)
    (ha : ∀ i, a i * star (a i) = 1) (hB : B * star B = 1)
    (hbraid : diagonal a * B * diagonal a = B * diagonal a * B)
    (hirr : ∀ M : Matrix n n ℂ, M * diagonal a = diagonal a * M → M * B = B * M →
      ∃ c : ℂ, M = c • (1 : Matrix n n ℂ))
    (hsum : ∑ i, a i ≠ 0) :
    (diagonal a ^ 3 * star B ^ 3).trace =
      ((∑ i, a i) * (∑ i, star (a i)) - 1) *
        (((∑ i, a i) * (∑ i, star (a i))) ^ 2 + 5 * ((∑ i, a i) * (∑ i, star (a i))) - 3 -
          2 * ((∑ i, a i) ^ 3 * ∏ i, star (a i) + (∑ i, star (a i)) ^ 3 * ∏ i, a i)) := by
  have hA := diagonal_mem_unitaryGroup ha
  have hB' : B ∈ unitaryGroup n ℂ := mem_unitaryGroup_iff.2 hB
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  have h := isIrreducibleBraidPair_of_commutant hA hB' hbraid hirr
  rw [h.trace_pow_three_mul_star_pow_three hn hA hB' (by rwa [trace_diagonal]), trace_diagonal,
    det_diagonal, star_sum, star_prod]
  ring

/-- Let `A` be a diagonal `2 × 2` matrix with entries `a i`, `a j` of absolute value one and `B`
a unitary matrix with `A B A = B A B` such that only the scalar matrices commute with `A` and
`B`. Then `tr (A B⁻¹) = 1 + a i / a j + a j / a i`. -/
theorem trace_diagonal_mul_star_of_card_two (hn : Fintype.card n = 2)
    (ha : ∀ i, a i * star (a i) = 1) (hB : B * star B = 1)
    (hbraid : diagonal a * B * diagonal a = B * diagonal a * B)
    (hirr : ∀ M : Matrix n n ℂ, M * diagonal a = diagonal a * M → M * B = B * M →
      ∃ c : ℂ, M = c • (1 : Matrix n n ℂ))
    {i j : n} (hij : i ≠ j) :
    (diagonal a * star B).trace = 1 + a i / a j + a j / a i := by
  have hA := diagonal_mem_unitaryGroup ha
  have hB' : B ∈ unitaryGroup n ℂ := mem_unitaryGroup_iff.2 hB
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  have h := isIrreducibleBraidPair_of_commutant hA hB' hbraid hirr
  have h1 := h.det_mul_trace_mul_star_of_card_two hn hB'
  have huniv : ({i, j} : Finset n) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hij, hn])
  have hdet : B.det = a i * a j := by
    rw [← h.det_eq, det_diagonal, ← huniv, Finset.prod_pair hij]
  have htr : (diagonal a).trace = a i + a j := by
    rw [trace_diagonal, ← huniv, Finset.sum_pair hij]
  have hi : a i ≠ 0 := left_ne_zero_of_mul_eq_one (ha i)
  have hj : a j ≠ 0 := left_ne_zero_of_mul_eq_one (ha j)
  rw [hdet, htr] at h1
  field_simp
  linear_combination h1

end Diagonal

end JonesRep.TubaWenzl
