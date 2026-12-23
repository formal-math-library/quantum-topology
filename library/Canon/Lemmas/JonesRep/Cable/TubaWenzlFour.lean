import Mathlib

/-!
# The trace of `A B⁻¹` in an irreducible representation of dimension four of the braid group `B₃`

Let `A` and `B` be unitary matrices of size four with `A B A = B A B`, where `A` is diagonal with
distinct diagonal entries `a i` and only the scalar matrices commute with both (an irreducible
unitary representation of the braid group on three strands, written in an eigenbasis of the
first generator).  Following Tuba and Wenzl, the half twist `Δ = A B A` and `τ = A B` satisfy
`Δ ^ 2 = τ ^ 3 = c`, a scalar; in dimension four the eigenvalues of `Δ` have multiplicities
`(2, 2)` and those of `τ` have multiplicities `(2, 1, 1)`.  Hence `tr Δ = 0`, the trace `μ` of
`τ` is its double eigenvalue, the determinants give `μ ^ 2 = det A`, and the characteristic
equation of `A`, multiplied by `Δ A⁻¹`, gives the trace of `A B⁻¹`.

* `JonesRep.exists_trace_mul_star_of_braid_of_card_eq_four`: there is `μ` with
  `μ ^ 2 = ∏ i, a i`, `tr (A B) = μ` and `tr (A B⁻¹) = |e₁|² - 1 - e₂ / μ`, where `e₁ = ∑ i, a i`
  and `e₂ = (e₁ ^ 2 - ∑ i, a i ^ 2) / 2`.

The multiplicities are obtained as follows.  If `τ` satisfied a quadratic equation, then
`Δ τ + τ Δ - x Δ` would be central and `A = τ⁻¹ Δ` would satisfy a quadratic equation, which a
diagonal matrix with three distinct entries does not; so all three cube roots of `c` are roots of
the characteristic polynomial of `τ`.  A common eigenvector of `Δ` and `τ` is a common
eigenvector of `A` and `B`, which irreducibility excludes; so each eigenprojection of `Δ` meets
the eigenprojection of `τ` of rank two in zero, and has rank at most two.
-/

namespace JonesRep

open Matrix Polynomial

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- A diagonal matrix with three distinct diagonal entries satisfies no quadratic equation. -/
private theorem diagonal_mul_self_ne {a : N → ℂ} (hinj : Function.Injective a)
    (hcard : 2 < Fintype.card N) (p q : ℂ) :
    diagonal a * diagonal a ≠ p • diagonal a + q • (1 : Matrix N N ℂ) := by
  intro h
  obtain ⟨i, j, k, hij, hik, hjk⟩ := Fintype.two_lt_card_iff.1 hcard
  have e : ∀ l, a l * a l = p * a l + q := by
    intro l
    have := congrFun (congrFun h l) l
    simpa [diagonal_mul_diagonal] using this
  have h1 : (a i - a j) * (a i + a j - p) = 0 := by linear_combination e i - e j
  have h2 : (a i - a k) * (a i + a k - p) = 0 := by linear_combination e i - e k
  have h3 : a i + a j = p := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd (hinj (sub_eq_zero.1 h)) hij
    · linear_combination h
  have h4 : a i + a k = p := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd (hinj (sub_eq_zero.1 h)) hik
    · linear_combination h
  exact hjk (hinj (by linear_combination h3 - h4))

/-- Let `Δ = τ A` with `Δ² = c`, where only the scalar matrices commute with `Δ` and `τ`.  If `τ`
satisfies a quadratic equation with non-zero constant term, then so does `A`. -/
private theorem exists_mul_self_eq_of_quadratic {A Δ τ : Matrix N N ℂ} {c x y : ℂ}
    (hΔ : Δ = τ * A) (hΔ2 : Δ * Δ = c • 1)
    (hcen : ∀ X : Matrix N N ℂ, X * Δ = Δ * X → X * τ = τ * X → ∃ w : ℂ, X = w • 1)
    (hq : τ * τ = x • τ + y • 1) (hy : y ≠ 0) :
    ∃ p q : ℂ, A * A = p • A + q • 1 := by
  have c1 : (Δ * τ + τ * Δ - x • Δ) * Δ = Δ * (Δ * τ + τ * Δ - x • Δ) := by
    have e1 : τ * Δ * Δ = c • τ := by rw [mul_assoc, hΔ2, mul_smul_comm, mul_one]
    have e2 : Δ * (Δ * τ) = c • τ := by rw [← mul_assoc, hΔ2, smul_mul_assoc, one_mul]
    rw [sub_mul, add_mul, mul_sub, mul_add, e1, e2, mul_assoc Δ τ Δ, smul_mul_assoc,
      mul_smul_comm]
    abel
  have c2 : (Δ * τ + τ * Δ - x • Δ) * τ = τ * (Δ * τ + τ * Δ - x • Δ) := by
    have e1 : Δ * τ * τ = x • (Δ * τ) + y • Δ := by
      rw [mul_assoc, hq, mul_add, mul_smul_comm, mul_smul_comm, mul_one]
    have e2 : τ * (τ * Δ) = x • (τ * Δ) + y • Δ := by
      rw [← mul_assoc, hq, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
    rw [sub_mul, add_mul, mul_sub, mul_add, e1, e2, smul_mul_assoc, mul_smul_comm,
      mul_assoc τ Δ τ]
    abel
  obtain ⟨w, hw⟩ := hcen _ c1 c2
  have h1 : (τ - x • 1) * τ = y • 1 := by
    rw [sub_mul, smul_mul_assoc, one_mul, hq]
    abel
  have h2 : (τ - x • 1) * Δ = y • A := by
    rw [hΔ, ← mul_assoc, h1, smul_mul_assoc, one_mul]
  have h3 : Δ * (τ - x • 1) = w • 1 - τ * Δ := by
    rw [← hw, mul_sub, mul_smul_comm, mul_one]
    abel
  have h4 : (τ - x • 1) * Δ * ((τ - x • 1) * Δ) = (w * y) • A - (y * c) • 1 := by
    calc (τ - x • 1) * Δ * ((τ - x • 1) * Δ)
        = (τ - x • 1) * (Δ * (τ - x • 1)) * Δ := by simp only [mul_assoc]
      _ = (τ - x • 1) * (w • 1 - τ * Δ) * Δ := by rw [h3]
      _ = w • ((τ - x • 1) * Δ) - (τ - x • 1) * τ * (Δ * Δ) := by
          rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc]
          simp only [mul_assoc]
      _ = (w * y) • A - (y * c) • 1 := by
          rw [h2, h1, hΔ2, smul_smul, smul_mul_smul_comm, mul_one]
  rw [h2, smul_mul_smul_comm] at h4
  refine ⟨w / y, -c / y, ?_⟩
  have h6 : A * A = (y * y)⁻¹ • ((y * y) • (A * A)) := by
    rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hy hy), one_smul]
  rw [h6, h4, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2 <;> field_simp

/-- A matrix that commutes with an invertible matrix commutes with its inverse. -/
private theorem mul_inverse_comm {X U U' : Matrix N N ℂ} (h : X * U = U * X) (h1 : U * U' = 1)
    (h2 : U' * U = 1) : X * U' = U' * X := by
  calc X * U' = U' * U * X * U' := by rw [h2, one_mul]
    _ = U' * (X * U) * U' := by rw [h]; simp only [mul_assoc]
    _ = U' * X * (U * U') := by simp only [mul_assoc]
    _ = U' * X := by rw [h1, mul_one]

/-- If only the scalar matrices commute with a diagonal matrix with distinct diagonal entries
and with a unitary matrix `B`, then the two matrices have no common eigenvector. -/
private theorem eq_zero_of_mulVec_eq_smul {a : N → ℂ} {B : Matrix N N ℂ}
    (hinj : Function.Injective a) (hB : B * star B = 1) (hcard : 1 < Fintype.card N)
    (hirr : ∀ X : Matrix N N ℂ, X * diagonal a = diagonal a * X → X * B = B * X →
      ∃ c : ℂ, X = c • 1)
    {v : N → ℂ} {α β : ℂ} (hA : diagonal a *ᵥ v = α • v) (hBv : B *ᵥ v = β • v) : v = 0 := by
  by_contra hv
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have hα : a i₀ = α := by
    have := congrFun hA i₀
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
    exact mul_right_cancel₀ hi₀ this
  have hv0 : ∀ j, j ≠ i₀ → v j = 0 := by
    intro j hj
    have := congrFun hA j
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
    by_contra hvj
    exact hj (hinj ((mul_right_cancel₀ hvj this).trans hα.symm))
  have hcol : ∀ k, k ≠ i₀ → B k i₀ = 0 := by
    intro k hk
    have := congrFun hBv k
    rw [mulVec, dotProduct, Finset.sum_eq_single i₀, Pi.smul_apply, smul_eq_mul, hv0 k hk,
      mul_zero] at this
    · exact (mul_eq_zero.1 this).resolve_right hi₀
    · intro j _ hj
      rw [hv0 j hj, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hB' : star B * B = 1 := mul_eq_one_comm.1 hB
  have hinv : star B *ᵥ (B *ᵥ v) = v := by rw [mulVec_mulVec, hB', one_mulVec]
  have hβ : β ≠ 0 := by
    intro h0
    rw [hBv, h0, zero_smul, mulVec_zero] at hinv
    exact hv hinv.symm
  have hrow : ∀ k, k ≠ i₀ → B i₀ k = 0 := by
    intro k hk
    have h1 : star B *ᵥ v = β⁻¹ • v := by
      rw [hBv, mulVec_smul] at hinv
      calc star B *ᵥ v = β⁻¹ • (β • star B *ᵥ v) := by
            rw [smul_smul, inv_mul_cancel₀ hβ, one_smul]
        _ = β⁻¹ • v := by rw [hinv]
    have h2 := congrFun h1 k
    rw [mulVec, dotProduct, Finset.sum_eq_single i₀, Pi.smul_apply, smul_eq_mul, hv0 k hk,
      mul_zero, star_apply] at h2
    · exact star_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hi₀)
    · intro j _ hj
      rw [hv0 j hj, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have c1 : diagonal (Pi.single i₀ (1 : ℂ)) * diagonal a =
      diagonal a * diagonal (Pi.single i₀ 1) := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  have c2 : diagonal (Pi.single i₀ (1 : ℂ)) * B = B * diagonal (Pi.single i₀ 1) := by
    ext k l
    rw [diagonal_mul, mul_diagonal]
    by_cases hk : k = i₀
    · by_cases hl : l = i₀
      · subst hk; subst hl
        simp
      · subst hk
        simp [hrow l hl, hl]
    · by_cases hl : l = i₀
      · subst hl
        simp [hcol k hk, hk]
      · simp [hk, hl]
  obtain ⟨c', hc'⟩ := hirr _ c1 c2
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card hcard i₀
  have e1 := congrFun (congrFun hc' j) j
  have e2 := congrFun (congrFun hc' i₀) i₀
  simp [hj] at e1
  simp at e2
  rw [← e1] at e2
  exact one_ne_zero e2

/-- The rank of an idempotent matrix is its trace. -/
private theorem rank_eq_trace_of_mul_self {P : Matrix N N ℂ} (hP : P * P = P) :
    ((P.rank : ℕ) : ℂ) = P.trace := by
  have h1 : IsIdempotentElem P.toLin' := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hP]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ h1).trace]
  rfl

omit [DecidableEq N] in
/-- Two idempotent matrices whose ranges meet in zero have ranks of sum at most the size. -/
private theorem rank_add_rank_le {P Q : Matrix N N ℂ} (hP : P * P = P) (hQ : Q * Q = Q)
    (h : ∀ v : N → ℂ, P *ᵥ v = v → Q *ᵥ v = v → v = 0) :
    P.rank + Q.rank ≤ Fintype.card N := by
  have hinf : LinearMap.range P.mulVecLin ⊓ LinearMap.range Q.mulVecLin = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine h v ?_ ?_
    · rw [← hx, Matrix.mulVecLin_apply, mulVec_mulVec, hP]
    · rw [← hy, Matrix.mulVecLin_apply, mulVec_mulVec, hQ]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range P.mulVecLin)
    (LinearMap.range Q.mulVecLin)
  rw [hinf, finrank_bot, add_zero] at h1
  have hle := Submodule.finrank_le
    (LinearMap.range P.mulVecLin ⊔ LinearMap.range Q.mulVecLin)
  rw [Module.finrank_fintype_fun_eq_card] at hle
  unfold Matrix.rank
  omega


/-- A complex number `r` with `r ^ 3 ≠ c` is no root of the characteristic polynomial of a
matrix `τ` with `τ ^ 3 = c`. -/
private theorem pow_three_eq_of_isRoot_charpoly {τ : Matrix N N ℂ} {c r : ℂ}
    (hτ : τ * τ * τ = c • 1) (hr : IsRoot τ.charpoly r) : r ^ 3 = c := by
  by_contra hne
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.mem_iff] at hr
  apply hr
  have h1 : (algebraMap ℂ (Matrix N N ℂ) r - τ) *
      ((r ^ 3 - c)⁻¹ • ((r ^ 2) • (1 : Matrix N N ℂ) + r • τ + τ * τ)) = 1 := by
    have h2 : (algebraMap ℂ (Matrix N N ℂ) r - τ) * ((r ^ 2) • (1 : Matrix N N ℂ) + r • τ + τ * τ)
        = (r ^ 3 - c) • (1 : Matrix N N ℂ) := by
      rw [Algebra.algebraMap_eq_smul_one, sub_smul, ← hτ]
      simp only [mul_add, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc]
      module
    rw [mul_smul_comm, h2, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul]
  exact IsUnit.of_mul_eq_one _ h1

/-- A root `r` of `X ^ 3 - c`, with the other two roots `s` and `t`, is a root of the
characteristic polynomial of a matrix `τ` with `τ ^ 3 = c` that satisfies no quadratic
equation with non-zero constant term. -/
private theorem isRoot_charpoly_of_pow_three {τ : Matrix N N ℂ} {c r s t : ℂ}
    (hτ : τ * τ * τ = c • 1)
    (hnq : ∀ x y : ℂ, y ≠ 0 → τ * τ ≠ x • τ + y • 1)
    (h1 : r + s + t = 0) (h2 : r * s + r * t + s * t = 0) (h3 : r * s * t = c) (hst : s * t ≠ 0) :
    IsRoot τ.charpoly r := by
  by_contra hr
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.mem_iff, not_not] at hr
  have e : (algebraMap ℂ (Matrix N N ℂ) r - τ) * (τ * τ - (s + t) • τ + (s * t) • 1) = 0 := by
    have e1 : (algebraMap ℂ (Matrix N N ℂ) r - τ) * (τ * τ - (s + t) • τ + (s * t) • 1) =
        (r + s + t) • (τ * τ) - (r * s + r * t + s * t) • τ + (r * s * t) • (1 : Matrix N N ℂ)
          - τ * τ * τ := by
      rw [Algebra.algebraMap_eq_smul_one]
      simp only [mul_add, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        mul_assoc]
      module
    rw [e1, h1, h2, h3, hτ]
    simp
  have e2 := (hr.mul_right_eq_zero).1 e
  refine hnq (s + t) (-(s * t)) (neg_ne_zero.2 hst) ?_
  rw [neg_smul]
  exact eq_add_neg_of_add_eq (sub_eq_zero.1 (by rw [← e2]; abel))

/-- **The spectrum of a matrix of order three up to a scalar.**  Let `τ` be a `4 × 4` matrix
with `τ ^ 3 = c ≠ 0` that satisfies no quadratic equation with non-zero constant term.  Then
each cube root of `c` is an eigenvalue, one of them, `μ`, twice: the trace of `τ` is `μ` and
the determinant is `c μ`. -/
private theorem exists_trace_det_of_pow_three {τ : Matrix N N ℂ} {c : ℂ}
    (hcard : Fintype.card N = 4) (hτ : τ * τ * τ = c • 1) (hc : c ≠ 0)
    (hnq : ∀ x y : ℂ, y ≠ 0 → τ * τ ≠ x • τ + y • 1) :
    ∃ μ : ℂ, μ ^ 3 = c ∧ τ.trace = μ ∧ τ.det = c * μ := by
  obtain ⟨m, hm⟩ : ∃ z : ℂ, z ^ 3 = c := IsAlgClosed.exists_pow_nat_eq c (by norm_num)
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z ^ 2 = -3 := IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, ω ^ 2 + ω + 1 = 0 := ⟨(-1 + z) / 2, by linear_combination (1 / 4) * hz⟩
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hc (by simpa using hm.symm)
  have hω0 : ω ≠ 0 := by
    rintro rfl
    norm_num at hω
  have hω1 : ω ≠ 1 := by
    rintro rfl
    norm_num at hω
  have hωm : ω ≠ -1 := by
    rintro rfl
    norm_num at hω
  -- the three cube roots of `c`
  have s1 : m + m * ω + m * ω ^ 2 = 0 := by linear_combination m * hω
  have s2 : m * (m * ω) + m * (m * ω ^ 2) + m * ω * (m * ω ^ 2) = 0 := by
    linear_combination (m ^ 2 * ω) * hω
  have s3 : m * (m * ω) * (m * ω ^ 2) = c := by
    linear_combination hm + m ^ 3 * hω3
  have r0 : IsRoot τ.charpoly m :=
    isRoot_charpoly_of_pow_three hτ hnq s1 s2 s3
      (mul_ne_zero (mul_ne_zero hm0 hω0) (mul_ne_zero hm0 (pow_ne_zero 2 hω0)))
  have r1 : IsRoot τ.charpoly (m * ω) :=
    isRoot_charpoly_of_pow_three hτ hnq (s := m) (t := m * ω ^ 2) (by linear_combination s1)
      (by linear_combination s2) (by linear_combination s3)
      (mul_ne_zero hm0 (mul_ne_zero hm0 (pow_ne_zero 2 hω0)))
  have r2 : IsRoot τ.charpoly (m * ω ^ 2) :=
    isRoot_charpoly_of_pow_three hτ hnq (s := m) (t := m * ω) (by linear_combination s1)
      (by linear_combination s2) (by linear_combination s3)
      (mul_ne_zero hm0 (mul_ne_zero hm0 hω0))
  have hne : τ.charpoly ≠ 0 := (Matrix.charpoly_monic τ).ne_zero
  have hcardR : Multiset.card τ.charpoly.roots = 4 := by
    have : Nonempty N := Fintype.card_pos_iff.1 (by omega)
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, hcard]
  have d01 : m ≠ m * ω := by
    intro h
    exact hω1 (mul_left_cancel₀ hm0 (by linear_combination -h))
  have d02 : m ≠ m * ω ^ 2 := by
    intro h
    have h' : ω ^ 2 = 1 := mul_left_cancel₀ hm0 (by linear_combination -h)
    have : (ω - 1) * (ω + 1) = 0 := by linear_combination h'
    rcases mul_eq_zero.1 this with h'' | h''
    · exact hω1 (by linear_combination h'')
    · exact hωm (by linear_combination h'')
  have d12 : m * ω ≠ m * ω ^ 2 := by
    intro h
    have h' : ω = ω ^ 2 := mul_left_cancel₀ hm0 h
    have : ω * (ω - 1) = 0 := by linear_combination -h'
    rcases mul_eq_zero.1 this with h'' | h''
    · exact hω0 h''
    · exact hω1 (by linear_combination h'')
  have hle : (m ::ₘ m * ω ::ₘ {m * ω ^ 2} : Multiset ℂ) ≤ τ.charpoly.roots := by
    rw [Multiset.le_iff_subset]
    · intro x hx
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (mem_roots hne).2 r0
      · exact (mem_roots hne).2 r1
      · exact (mem_roots hne).2 r2
    · simp [d01, d02, d12]
  obtain ⟨T, hT⟩ := Multiset.le_iff_exists_add.1 hle
  have hTc : Multiset.card T = 1 := by
    have := congrArg Multiset.card hT
    rw [hcardR, Multiset.card_add] at this
    simp at this
    omega
  obtain ⟨μ, rfl⟩ := Multiset.card_eq_one.1 hTc
  have hμ : IsRoot τ.charpoly μ := by
    rw [← mem_roots hne, hT]
    simp
  refine ⟨μ, pow_three_eq_of_isRoot_charpoly hτ hμ, ?_, ?_⟩
  · rw [Matrix.trace_eq_sum_roots_charpoly, hT]
    simp only [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_singleton]
    linear_combination s1
  · rw [Matrix.det_eq_prod_roots_charpoly, hT]
    simp only [Multiset.prod_add, Multiset.prod_cons, Multiset.prod_singleton]
    linear_combination μ * s3

/-- **The determinant of a traceless matrix of order two up to a scalar.**  A `4 × 4` matrix
`Δ` with `Δ ^ 2 = c ≠ 0` and trace zero has determinant `c ^ 2`. -/
private theorem det_eq_sq_of_mul_self {Δ : Matrix N N ℂ} {c : ℂ} (hcard : Fintype.card N = 4)
    (hΔ : Δ * Δ = c • 1) (hc : c ≠ 0) (htr : Δ.trace = 0) : Δ.det = c ^ 2 := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ ^ 2 = c := IsAlgClosed.exists_pow_nat_eq c (by norm_num)
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    exact hc (by simpa using hκ.symm)
  have hne : Δ.charpoly ≠ 0 := (Matrix.charpoly_monic Δ).ne_zero
  have hroot : ∀ r ∈ Δ.charpoly.roots, r = κ ∨ r = -κ := by
    intro r hr
    rw [mem_roots hne] at hr
    have h2 : r ^ 2 = c := by
      by_contra hne2
      rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.mem_iff] at hr
      apply hr
      have h1 : (algebraMap ℂ (Matrix N N ℂ) r - Δ) *
          ((r ^ 2 - c)⁻¹ • (r • (1 : Matrix N N ℂ) + Δ)) = 1 := by
        have h2 : (algebraMap ℂ (Matrix N N ℂ) r - Δ) * (r • (1 : Matrix N N ℂ) + Δ)
            = (r ^ 2 - c) • (1 : Matrix N N ℂ) := by
          rw [Algebra.algebraMap_eq_smul_one, sub_smul, ← hΔ]
          simp only [mul_add, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
          module
        rw [mul_smul_comm, h2, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne2), one_smul]
      exact IsUnit.of_mul_eq_one _ h1
    have h3 : (r - κ) * (r + κ) = 0 := by linear_combination h2 - hκ
    rcases mul_eq_zero.1 h3 with h | h
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination h)
  have hcardR : Multiset.card Δ.charpoly.roots = 4 := by
    have : Nonempty N := Fintype.card_pos_iff.1 (by omega)
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, hcard]
  have hsum : Δ.charpoly.roots.sum = 0 := by
    rw [← Matrix.trace_eq_sum_roots_charpoly]
    exact htr
  rw [Matrix.det_eq_prod_roots_charpoly]
  generalize Δ.charpoly.roots = R at hroot hcardR hsum
  obtain ⟨r1, r2, r3, r4, rfl⟩ := Multiset.card_eq_four.1 hcardR
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
  simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
  have e1 := hroot r1 (by simp)
  have e2 := hroot r2 (by simp)
  have e3 := hroot r3 (by simp)
  have e4 := hroot r4 (by simp)
  rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl <;> rcases e3 with rfl | rfl <;>
    rcases e4 with rfl | rfl
  all_goals first
    | (rw [← hκ]; ring1)
    | (exfalso; apply hκ0; linear_combination (1 / 2 : ℂ) * hsum)
    | (exfalso; apply hκ0; linear_combination (-1 / 2 : ℂ) * hsum)


/-- The equation of degree four of a family `x` of four non-zero complex numbers, divided by
the square of the variable; `y` is the family of the inverses. -/
private theorem fin_four_identity (x y : Fin 4 → ℂ) (h : ∀ k, x k * y k = 1) (k : Fin 4) :
    x k ^ 2 - (∑ i, x i) * x k + ((∑ i, x i) ^ 2 - ∑ i, x i ^ 2) / 2
      - (∏ i, x i) * (∑ i, y i) * y k + (∏ i, x i) * y k ^ 2 = 0 := by
  have hx : ∀ k, x k ≠ 0 := fun k hk => by simpa [hk] using h k
  have hy : ∀ k, y k = (x k)⁻¹ := fun k => eq_inv_of_mul_eq_one_right (h k)
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, hy]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> field_simp <;> ring

/-- **The characteristic equation of a unitary diagonal matrix of size four**, divided by the
square of the matrix. -/
private theorem diagonal_charpoly_identity {a : N → ℂ} (hcard : Fintype.card N = 4)
    (ha : ∀ i, a i * star (a i) = 1) :
    diagonal a * diagonal a - (∑ i, a i) • diagonal a
      + (((∑ i, a i) ^ 2 - ∑ i, a i ^ 2) / 2) • (1 : Matrix N N ℂ)
      - ((∏ i, a i) * ∑ i, star (a i)) • diagonal (fun i => star (a i))
      + (∏ i, a i) • (diagonal (fun i => star (a i)) * diagonal (fun i => star (a i))) = 0 := by
  let e : Fin 4 ≃ N := (Fintype.equivFinOfCardEq hcard).symm
  have key := fun k => fin_four_identity (fun k => a (e k)) (fun k => star (a (e k)))
    (fun k => ha (e k)) k
  rw [Equiv.sum_comp e a, Equiv.sum_comp e (fun i => a i ^ 2), Equiv.prod_comp e a,
    Equiv.sum_comp e (fun i => star (a i))] at key
  ext i j
  by_cases hij : i = j
  · subst hij
    have := key (e.symm i)
    simp only [Equiv.apply_symm_apply] at this
    simp only [diagonal_mul_diagonal, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      diagonal_apply_eq, Matrix.one_apply_eq, Matrix.zero_apply, smul_eq_mul]
    linear_combination this
  · simp [diagonal_mul_diagonal, hij]


/-- The trace formula for abstract data: `A'` is the inverse and the adjoint of `A`, the
numbers `e₁`, `e₂`, `e₄` are the coefficients of the characteristic equation of `A` and `e₁'` is
the trace of `A'`. -/
private theorem exists_trace_mul_star_aux {A A' B : Matrix N N ℂ} {e₁ e₁' e₂ e₄ : ℂ}
    (hcard : Fintype.card N = 4) (hAA' : A * A' = 1) (hstarA : star A = A')
    (hB : B * star B = 1) (hbraid : A * B * A = B * A * B)
    (hirr : ∀ X : Matrix N N ℂ, X * A = A * X → X * B = B * X → ∃ c : ℂ, X = c • 1)
    (hnq : ∀ p q : ℂ, A * A ≠ p • A + q • 1)
    (hnoeig : ∀ (v : N → ℂ) (α β : ℂ), A *ᵥ v = α • v → B *ᵥ v = β • v → v = 0)
    (hdet : A.det = e₄) (htr : A.trace = e₁)
    (hCH : A * A - e₁ • A + e₂ • (1 : Matrix N N ℂ) - (e₄ * e₁') • A' + e₄ • (A' * A') = 0) :
    ∃ μ : ℂ, μ ^ 2 = e₄ ∧ (A * B).trace = μ ∧
      (A * star B).trace = e₁ * e₁' - 1 - e₂ / μ := by
  obtain ⟨i₀⟩ : Nonempty N := Fintype.card_pos_iff.1 (by omega)
  have hA'A : A' * A = 1 := mul_eq_one_comm.1 hAA'
  have hB'B : star B * B = 1 := mul_eq_one_comm.1 hB
  obtain ⟨B', hB'⟩ : ∃ B', B' = star B := ⟨_, rfl⟩
  rw [← hB'] at hB hB'B ⊢
  -- the half twist `Δ` and the element `τ` of order three, with their inverses
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = A * B := ⟨_, rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = τ * A := ⟨_, rfl⟩
  obtain ⟨τ', hτ'⟩ : ∃ τ', τ' = B' * A' := ⟨_, rfl⟩
  obtain ⟨Δ', hΔ'⟩ : ∃ Δ', Δ' = A' * τ' := ⟨_, rfl⟩
  have hττ' : τ * τ' = 1 := by
    rw [hτ, hτ']
    calc A * B * (B' * A') = A * (B * B') * A' := by simp only [mul_assoc]
      _ = 1 := by rw [hB, mul_one, hAA']
  have hτ'τ : τ' * τ = 1 := mul_eq_one_comm.1 hττ'
  have hΔΔ' : Δ * Δ' = 1 := by
    rw [hΔ, hΔ']
    calc τ * A * (A' * τ') = τ * (A * A') * τ' := by simp only [mul_assoc]
      _ = 1 := by rw [hAA', mul_one, hττ']
  have hΔ'Δ : Δ' * Δ = 1 := mul_eq_one_comm.1 hΔΔ'
  have hstarτ : star τ = τ' := by rw [hτ, hτ', star_mul, hstarA, hB']
  have hstarΔ : star Δ = Δ' := by rw [hΔ, hΔ', star_mul, hstarA, hstarτ]
  have hAeq : A = τ' * Δ := by rw [hΔ, ← mul_assoc, hτ'τ, one_mul]
  have hBeq : B = A' * τ := by rw [hτ, ← mul_assoc, hA'A, one_mul]
  -- conjugation by `Δ` exchanges `A` and `B`
  have f1 : Δ * A = B * Δ := by
    rw [hΔ, hτ]
    calc A * B * A * A = B * A * B * A := by rw [hbraid]
      _ = B * (A * B * A) := by simp only [mul_assoc]
  have f2 : Δ * B = A * Δ := by
    rw [hΔ, hτ]
    calc A * B * A * B = A * (B * A * B) := by simp only [mul_assoc]
      _ = A * (A * B * A) := by rw [← hbraid]
  have f3 : τ * τ * τ = Δ * Δ := by
    rw [hΔ, hτ]
    calc A * B * (A * B) * (A * B) = A * B * A * (B * A * B) := by simp only [mul_assoc]
      _ = A * B * A * (A * B * A) := by rw [← hbraid]
  -- the square of `Δ` is central, hence a scalar
  obtain ⟨c, hc⟩ : ∃ c : ℂ, Δ * Δ = c • 1 := by
    apply hirr
    · calc Δ * Δ * A = Δ * (Δ * A) := mul_assoc _ _ _
        _ = Δ * (B * Δ) := by rw [f1]
        _ = Δ * B * Δ := (mul_assoc _ _ _).symm
        _ = A * Δ * Δ := by rw [f2]
        _ = A * (Δ * Δ) := mul_assoc _ _ _
    · calc Δ * Δ * B = Δ * (Δ * B) := mul_assoc _ _ _
        _ = Δ * (A * Δ) := by rw [f2]
        _ = Δ * A * Δ := (mul_assoc _ _ _).symm
        _ = B * Δ * Δ := by rw [f1]
        _ = B * (Δ * Δ) := mul_assoc _ _ _
  have hΔ2' : Δ * Δ * (Δ' * Δ') = 1 := by
    calc Δ * Δ * (Δ' * Δ') = Δ * (Δ * Δ') * Δ' := by simp only [mul_assoc]
      _ = 1 := by rw [hΔΔ', mul_one, hΔΔ']
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [hc, zero_smul, zero_mul] at hΔ2'
    have := congrFun (congrFun hΔ2' i₀) i₀
    simp at this
  have hτ3 : τ * τ * τ = c • 1 := f3.trans hc
  -- the matrices commuting with `Δ` and `τ` are the scalar matrices
  have hcen : ∀ X : Matrix N N ℂ, X * Δ = Δ * X → X * τ = τ * X → ∃ w : ℂ, X = w • 1 := by
    intro X h1 h2
    have h3 : X * τ' = τ' * X := mul_inverse_comm h2 hττ' hτ'τ
    have h4 : X * A = A * X := by
      rw [hAeq]
      calc X * (τ' * Δ) = X * τ' * Δ := (mul_assoc _ _ _).symm
        _ = τ' * X * Δ := by rw [h3]
        _ = τ' * (X * Δ) := mul_assoc _ _ _
        _ = τ' * (Δ * X) := by rw [h1]
        _ = τ' * Δ * X := (mul_assoc _ _ _).symm
    have h5 : X * A' = A' * X := mul_inverse_comm h4 hAA' hA'A
    refine hirr X h4 ?_
    rw [hBeq]
    calc X * (A' * τ) = X * A' * τ := (mul_assoc _ _ _).symm
      _ = A' * X * τ := by rw [h5]
      _ = A' * (X * τ) := mul_assoc _ _ _
      _ = A' * (τ * X) := by rw [h2]
      _ = A' * τ * X := (mul_assoc _ _ _).symm
  -- `τ` satisfies no quadratic equation: its trace and determinant
  have hnqτ : ∀ x y : ℂ, y ≠ 0 → τ * τ ≠ x • τ + y • 1 := by
    intro x y hy hq
    obtain ⟨p, q, hpq⟩ := exists_mul_self_eq_of_quadratic hΔ hc hcen hq hy
    exact hnq p q hpq
  obtain ⟨μ, hμ3, htrτ, hdetτ⟩ := exists_trace_det_of_pow_three hcard hτ3 hc0 hnqτ
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact hc0 (by simpa using hμ3.symm)
  have hcc : c * star c = 1 := by
    have h1 : Δ * Δ * star (Δ * Δ) = 1 := by rw [star_mul, hstarΔ, hΔ2']
    rw [hc, star_smul, star_one, smul_mul_smul_comm, mul_one] at h1
    have := congrFun (congrFun h1 i₀) i₀
    simpa using this
  have hμμ : μ * star μ = 1 := by
    have h1 : (μ * star μ) ^ 3 = 1 := by rw [mul_pow, ← star_pow, hμ3, hcc]
    have h2 : μ * star μ = ((Complex.normSq μ : ℝ) : ℂ) := Complex.mul_conj μ
    rw [h2] at h1 ⊢
    have h3 : (Complex.normSq μ) ^ 3 = 1 := by exact_mod_cast h1
    have h4 : Complex.normSq μ = 1 :=
      (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg μ) (by norm_num)).1 h3
    rw [h4]
    norm_num
  have hτ2 : τ * τ = c • τ' := by
    calc τ * τ = τ * τ * (τ * τ') := by rw [hττ', mul_one]
      _ = τ * τ * τ * τ' := (mul_assoc _ _ _).symm
      _ = c • τ' := by rw [hτ3, smul_mul_assoc, one_mul]
  have htrτ' : τ'.trace = star μ := by
    rw [← hstarτ, star_eq_conjTranspose, trace_conjTranspose, htrτ]
  have htrτ2 : (τ * τ).trace = μ ^ 2 := by
    rw [hτ2, trace_smul, htrτ', smul_eq_mul, ← hμ3]
    linear_combination μ ^ 2 * hμμ
  -- the eigenprojection of `τ` for the double eigenvalue `μ` has rank two
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = (3 : ℂ)⁻¹ •
      ((1 : Matrix N N ℂ) + μ⁻¹ • τ + (μ⁻¹ ^ 2) • (τ * τ)) := ⟨_, rfl⟩
  have hτQ : τ * Q = μ • Q := by
    rw [hQdef, mul_smul_comm, mul_add, mul_add, mul_one, mul_smul_comm, mul_smul_comm,
      ← mul_assoc, hτ3, ← hμ3]
    match_scalars <;> field_simp
  have hQQ : Q * Q = Q := by
    have h1 : τ * τ * Q = (μ ^ 2) • Q := by
      rw [mul_assoc, hτQ, mul_smul_comm, hτQ, smul_smul, sq]
    nth_rewrite 1 [hQdef]
    rw [smul_mul_assoc, add_mul, add_mul, one_mul, smul_mul_assoc, smul_mul_assoc, hτQ, h1]
    match_scalars
    field_simp
    norm_num
  have htrQ : Q.trace = 2 := by
    rw [hQdef, trace_smul, trace_add, trace_add, trace_smul, trace_smul, trace_one, htrτ,
      htrτ2, hcard]
    simp only [smul_eq_mul]
    field_simp
    norm_num
  have hQrank : Q.rank = 2 := by
    have := rank_eq_trace_of_mul_self hQQ
    rw [htrQ] at this
    exact_mod_cast this
  have hQv : ∀ v : N → ℂ, Q *ᵥ v = v → τ *ᵥ v = μ • v := by
    intro v hv
    calc τ *ᵥ v = τ *ᵥ (Q *ᵥ v) := by rw [hv]
      _ = (τ * Q) *ᵥ v := by rw [mulVec_mulVec]
      _ = μ • v := by rw [hτQ, smul_mulVec, hv]
  -- the two eigenprojections of `Δ` have rank at most two
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ ^ 2 = c := IsAlgClosed.exists_pow_nat_eq c (by norm_num)
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    exact hc0 (by simpa using hκ.symm)
  have key : ∀ ε : ℂ, ε ^ 2 = 1 → ∀ P : Matrix N N ℂ,
      P = (2 : ℂ)⁻¹ • ((1 : Matrix N N ℂ) + (ε * κ⁻¹) • Δ) → P * P = P ∧ P.rank ≤ 2 := by
    intro ε hε P hP
    have hε0 : ε ≠ 0 := by
      rintro rfl
      norm_num at hε
    have hΔP : Δ * P = (ε * κ) • P := by
      rw [hP, mul_smul_comm, mul_add, mul_one, mul_smul_comm, hc, ← hκ]
      match_scalars
      · field_simp
        linear_combination -hε
      · field_simp
    have hPP : P * P = P := by
      nth_rewrite 1 [hP]
      rw [smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, hΔP]
      match_scalars
      field_simp
      linear_combination hε
    refine ⟨hPP, ?_⟩
    have hle := rank_add_rank_le hPP hQQ ?_
    · omega
    · intro v hPv hQv'
      have h1 : τ *ᵥ v = μ • v := hQv v hQv'
      have h2 : Δ *ᵥ v = (ε * κ) • v := by
        calc Δ *ᵥ v = Δ *ᵥ (P *ᵥ v) := by rw [hPv]
          _ = (Δ * P) *ᵥ v := by rw [mulVec_mulVec]
          _ = (ε * κ) • v := by rw [hΔP, smul_mulVec, hPv]
      have h3 : τ' *ᵥ v = μ⁻¹ • v := by
        have h : τ' *ᵥ (τ *ᵥ v) = v := by rw [mulVec_mulVec, hτ'τ, one_mulVec]
        rw [h1, mulVec_smul] at h
        calc τ' *ᵥ v = μ⁻¹ • (μ • τ' *ᵥ v) := by rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul]
          _ = μ⁻¹ • v := by rw [h]
      have h4 : A *ᵥ v = (ε * κ * μ⁻¹) • v := by
        rw [hAeq, ← mulVec_mulVec, h2, mulVec_smul, h3, smul_smul]
      have hεκ : ε * κ * μ⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hε0 hκ0) (inv_ne_zero hμ0)
      have h5 : A' *ᵥ v = (ε * κ * μ⁻¹)⁻¹ • v := by
        have h : A' *ᵥ (A *ᵥ v) = v := by rw [mulVec_mulVec, hA'A, one_mulVec]
        rw [h4, mulVec_smul] at h
        calc A' *ᵥ v = (ε * κ * μ⁻¹)⁻¹ • ((ε * κ * μ⁻¹) • A' *ᵥ v) := by
              rw [smul_smul, inv_mul_cancel₀ hεκ, one_smul]
          _ = (ε * κ * μ⁻¹)⁻¹ • v := by rw [h]
      have h6 : B *ᵥ v = (μ * (ε * κ * μ⁻¹)⁻¹) • v := by
        rw [hBeq, ← mulVec_mulVec, h1, mulVec_smul, h5, smul_smul]
      exact hnoeig v _ _ h4 h6
  obtain ⟨P₁, hP₁⟩ : ∃ P, P = (2 : ℂ)⁻¹ • ((1 : Matrix N N ℂ) + (1 * κ⁻¹) • Δ) := ⟨_, rfl⟩
  obtain ⟨P₂, hP₂⟩ : ∃ P, P = (2 : ℂ)⁻¹ • ((1 : Matrix N N ℂ) + (-1 * κ⁻¹) • Δ) := ⟨_, rfl⟩
  obtain ⟨hPP₁, hr₁⟩ := key 1 (by norm_num) P₁ hP₁
  obtain ⟨hPP₂, hr₂⟩ := key (-1) (by norm_num) P₂ hP₂
  have hsum : P₁ + P₂ = 1 := by
    rw [hP₁, hP₂]
    match_scalars <;> ring
  have ht₁ := rank_eq_trace_of_mul_self hPP₁
  have ht₂ := rank_eq_trace_of_mul_self hPP₂
  have hsumN : P₁.rank + P₂.rank = 4 := by
    have h : ((P₁.rank + P₂.rank : ℕ) : ℂ) = 4 := by
      push_cast
      rw [ht₁, ht₂, ← trace_add, hsum, trace_one, hcard]
      norm_num
    exact_mod_cast h
  have hr₁' : P₁.rank = 2 := by omega
  -- so the trace of `Δ` vanishes and its determinant is `c ^ 2`
  have htrΔ : Δ.trace = 0 := by
    rw [hr₁', hP₁, trace_smul, trace_add, trace_one, trace_smul, hcard] at ht₁
    simp only [smul_eq_mul] at ht₁
    push_cast at ht₁
    have h : κ⁻¹ * Δ.trace = 0 := by linear_combination (-2 : ℂ) * ht₁
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hκ0)
  have hdetΔ : Δ.det = c ^ 2 := det_eq_sq_of_mul_self hcard hc hc0 htrΔ
  -- the determinants give `μ ^ 2 = e₄`
  have hμ2 : μ ^ 2 = e₄ := by
    have hdetτ' : τ.det = e₄ * B.det := by rw [hτ, det_mul, hdet]
    have hdetΔ' : Δ.det = e₄ * B.det * e₄ := by rw [hΔ, det_mul, hdetτ', hdet]
    rw [hdetΔ] at hdetΔ'
    rw [hdetτ] at hdetτ'
    have h1 : c * (c - μ * e₄) = 0 := by linear_combination hdetΔ' - e₄ * hdetτ'
    have h2 : c - μ * e₄ = 0 := (mul_eq_zero.1 h1).resolve_left hc0
    have h3 : μ * (μ ^ 2 - e₄) = 0 := by linear_combination hμ3 + h2
    have h4 := (mul_eq_zero.1 h3).resolve_left hμ0
    linear_combination h4
  -- the traces of `Δ A ^ k` for `k = 1, -1, -2, -3`
  have m1 : (Δ * A).trace = μ ^ 2 := by
    have hΔeq : Δ = c • Δ' := by
      calc Δ = Δ * (Δ * Δ') := by rw [hΔΔ', mul_one]
        _ = Δ * Δ * Δ' := (mul_assoc _ _ _).symm
        _ = c • Δ' := by rw [hc, smul_mul_assoc, one_mul]
    have h1 : Δ' * A = A' * B' := by
      calc Δ' * A = A' * B' * (A' * A) := by rw [hΔ', hτ']; simp only [mul_assoc]
        _ = A' * B' := by rw [hA'A, mul_one]
    rw [hΔeq, smul_mul_assoc, trace_smul, h1, trace_mul_comm, ← hτ', htrτ', smul_eq_mul, ← hμ3]
    linear_combination μ ^ 2 * hμμ
  have mm1 : (Δ * A').trace = μ := by
    rw [hΔ, mul_assoc, hAA', mul_one, htrτ]
  have htrB : B.trace = e₁ := by
    have h1 : B = Δ * A * Δ' := by rw [f1, mul_assoc, hΔΔ', mul_one]
    rw [h1, trace_mul_comm, ← mul_assoc, hΔ'Δ, one_mul, htr]
  have mm2 : (Δ * A' * A').trace = e₁ := by
    have h1 : Δ * A' * A' = A * B * A' := by
      rw [hΔ, mul_assoc τ A A', hAA', mul_one, hτ]
    rw [h1, trace_mul_comm, ← mul_assoc, hA'A, one_mul, htrB]
  have mm3 : (Δ * A' * A' * A').trace = (A * B').trace := by
    have h1 : Δ * A' * A' * A' = A * B * A' * A' := by
      rw [hΔ, mul_assoc τ A A', hAA', mul_one, hτ]
    have g1 : Δ * A' = B' * Δ := by
      calc Δ * A' = B' * (B * Δ) * A' := by rw [← mul_assoc, hB'B, one_mul]
        _ = B' * (Δ * A) * A' := by rw [f1]
        _ = B' * Δ * (A * A') := by simp only [mul_assoc]
        _ = B' * Δ := by rw [hAA', mul_one]
    have g2 : B * A' = Δ' * (A * B' * Δ) := by
      calc B * A' = Δ' * Δ * (B * A') := by rw [hΔ'Δ, one_mul]
        _ = Δ' * (Δ * B * A') := by simp only [mul_assoc]
        _ = Δ' * (A * (Δ * A')) := by rw [f2]; simp only [mul_assoc]
        _ = Δ' * (A * B' * Δ) := by rw [g1]; simp only [mul_assoc]
    rw [h1, trace_mul_comm, ← mul_assoc, ← mul_assoc, hA'A, one_mul, g2, trace_mul_comm,
      mul_assoc, hΔΔ', mul_one]
  -- the characteristic equation of `A`, multiplied by `Δ A⁻¹`
  have hfin : μ ^ 2 + e₂ * μ - e₄ * e₁' * e₁ + e₄ * (A * B').trace = 0 := by
    have h := congrArg (fun M => (Δ * A' * M).trace) hCH
    have t1 : Δ * A' * (A * A) = Δ * A := by
      rw [← mul_assoc, mul_assoc Δ A' A, hA'A, mul_one]
    have t2 : Δ * A' * A = Δ := by rw [mul_assoc, hA'A, mul_one]
    have t3 : Δ * A' * (A' * A') = Δ * A' * A' * A' := (mul_assoc _ _ _).symm
    simp only [mul_add, mul_sub, mul_smul_comm, mul_zero, trace_add, trace_sub, trace_smul,
      trace_zero, smul_eq_mul, mul_one, t1, t2, t3, m1, htrΔ, mm1, mm2, mm3] at h
    linear_combination h
  refine ⟨μ, hμ2, by rw [← hτ]; exact htrτ, ?_⟩
  rw [← hμ2] at hfin
  have h' : μ * (μ + e₂ - μ * e₁' * e₁ + μ * (A * B').trace) = 0 := by linear_combination hfin
  have h'' := (mul_eq_zero.1 h').resolve_left hμ0
  field_simp
  linear_combination h''

/-- **The Tuba–Wenzl trace formula in dimension four.**  Let `A` be a diagonal unitary matrix of
size four with distinct diagonal entries `a i` and let `B` be a unitary matrix with
`A B A = B A B`, such that only the scalar matrices commute with `A` and `B` (an irreducible
unitary representation of the braid group on three strands).  Then the trace `μ` of `A B` is a
square root of the determinant of `A`, and

`tr (A B⁻¹) = |e₁|² - 1 - e₂ / μ`,

where `e₁` and `e₂` are the first two elementary symmetric functions of the `a i`. -/
theorem exists_trace_mul_star_of_braid_of_card_eq_four {a : N → ℂ} {B : Matrix N N ℂ}
    (hcard : Fintype.card N = 4) (ha : ∀ i, a i * star (a i) = 1) (hinj : Function.Injective a)
    (hB : B * star B = 1) (hbraid : diagonal a * B * diagonal a = B * diagonal a * B)
    (hirr : ∀ X : Matrix N N ℂ, X * diagonal a = diagonal a * X → X * B = B * X →
      ∃ c : ℂ, X = c • 1) :
    ∃ μ : ℂ, μ ^ 2 = ∏ i, a i ∧ (diagonal a * B).trace = μ ∧
      (diagonal a * star B).trace = (∑ i, a i) * (∑ i, star (a i)) - 1 -
        ((∑ i, a i) ^ 2 - ∑ i, a i ^ 2) / 2 / μ := by
  have hAA' : diagonal a * diagonal (fun i => star (a i)) = 1 := by
    rw [diagonal_mul_diagonal, show (fun i => a i * star (a i)) = fun _ => (1 : ℂ) from funext ha,
      diagonal_one]
  have hstarA : star (diagonal a) = diagonal (fun i => star (a i)) := by
    rw [star_eq_conjTranspose, diagonal_conjTranspose]
    rfl
  exact exists_trace_mul_star_aux hcard hAA' hstarA hB hbraid hirr
    (diagonal_mul_self_ne hinj (by omega))
    (fun v α β h1 h2 => eq_zero_of_mulVec_eq_smul hinj hB (by omega) hirr h1 h2)
    (det_diagonal) (trace_diagonal a) (diagonal_charpoly_identity hcard ha)

end JonesRep
