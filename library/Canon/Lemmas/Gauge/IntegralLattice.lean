/-
The shortest skew-Hermitian matrices `X` with `exp (c X) = 1`.
-/
import Canon.Lemmas.Gauge.SpecialUnitary
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Periods of the exponential on skew-Hermitian matrices

For a positive real number `c`, the skew-Hermitian matrices `X` with `exp (c X) = 1` are the
unitary conjugates of the diagonal matrices with entries `(2 π i / c) m_j`, for integers `m_j`;
the trace of `X` is zero when the `m_j` have sum zero.  Hence the least value of `-tr (X * X)`
among the nonzero ones of trace zero is `2 (2 π / c) ^ 2`, attained at the diagonal matrix with
entries `2 π i / c`, `-2 π i / c`, `0`, …, `0`.

* `Gauge.isLeast_neg_trace_sq_specialUnitaryGroup`: the least value on the Lie algebra of
  `SU(n)`, for `n ≥ 2`.
* `Gauge.lieAlgebra_blockDiagonal_const`: the Lie algebra of the group of block diagonal
  matrices with equal blocks in a group `G`.
-/

open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

namespace Gauge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Integers of sum zero, not all zero, have sum of squares at least two. -/
theorem two_le_sum_sq_of_sum_eq_zero (m : n → ℤ) (hsum : ∑ j, m j = 0) {j₀ : n}
    (hj₀ : m j₀ ≠ 0) : 2 ≤ ∑ j, m j ^ 2 := by
  obtain ⟨j₁, hj₁, hm₁⟩ : ∃ j₁, j₁ ≠ j₀ ∧ m j₁ ≠ 0 := by
    by_contra h
    have h : ∀ j₁, j₁ ≠ j₀ → m j₁ = 0 := fun j₁ hj₁ => by
      by_contra hne
      exact h ⟨j₁, hj₁, hne⟩
    have : ∑ j, m j = m j₀ := by
      rw [Finset.sum_eq_single j₀]
      · intro b _ hb
        exact h b hb
      · intro hb
        exact absurd (Finset.mem_univ j₀) hb
    rw [this] at hsum
    exact hj₀ hsum
  have hsub : ({j₀, j₁} : Finset n) ⊆ Finset.univ := Finset.subset_univ _
  have hle : ∑ j ∈ ({j₀, j₁} : Finset n), m j ^ 2 ≤ ∑ j, m j ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => sq_nonneg _)
  rw [Finset.sum_pair hj₁.symm] at hle
  have h0 : 1 ≤ m j₀ ^ 2 := by
    have := sq_nonneg (m j₀)
    have h' : m j₀ ^ 2 ≠ 0 := pow_ne_zero 2 hj₀
    omega
  have h1 : 1 ≤ m j₁ ^ 2 := by
    have := sq_nonneg (m j₁)
    have h' : m j₁ ^ 2 ≠ 0 := pow_ne_zero 2 hm₁
    omega
  linarith

/-- For a skew-Hermitian matrix written as a unitary conjugate of a diagonal matrix with entries
`i d_j`, minus the trace of its square is the sum of the squares of the `d_j`. -/
theorem neg_trace_mul_self_unitary_diagonal {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (d : n → ℝ) :
    -((U * diagonal (fun j => Complex.I * (d j : ℂ)) * star U) *
        (U * diagonal (fun j => Complex.I * (d j : ℂ)) * star U)).trace.re = ∑ j, d j ^ 2 := by
  rw [unitary_mul_mul_star_mul_self hU, trace_unitary_mul_mul_star hU, diagonal_mul_diagonal,
    trace_diagonal]
  have : ∀ j, Complex.I * (d j : ℂ) * (Complex.I * (d j : ℂ)) = ((-(d j ^ 2) : ℝ) : ℂ) := by
    intro j
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  simp only [this]
  rw [← Complex.ofReal_sum, Complex.ofReal_re, Finset.sum_neg_distrib, neg_neg]

/-- The trace of a unitary conjugate of a diagonal matrix with entries `i d_j`. -/
theorem trace_unitary_diagonal {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (d : n → ℝ) :
    (U * diagonal (fun j => Complex.I * (d j : ℂ)) * star U).trace =
      Complex.I * ((∑ j, d j : ℝ) : ℂ) := by
  rw [trace_unitary_mul_mul_star hU, trace_diagonal, Complex.ofReal_sum, Finset.mul_sum]

/-- A skew-Hermitian matrix `X` with `exp (c X) = 1`, for `c > 0`, is a unitary conjugate of a
diagonal matrix with entries `(2 π i / c) m_j` for integers `m_j`. -/
theorem exists_integral_diagonal_of_exp_eq_one {c : ℝ} (hc : 0 < c) {X : Matrix n n ℂ}
    (hX : Xᴴ = -X) (hexp : NormedSpace.exp (c • X) = 1) :
    ∃ (U : Matrix n n ℂ) (m : n → ℤ), U ∈ unitaryGroup n ℂ ∧
      X = U * diagonal (fun j => Complex.I * ((2 * Real.pi / c * m j : ℝ) : ℂ)) * star U := by
  obtain ⟨U, d, hU, hXU⟩ := exists_unitary_diagonal_of_skewHermitian hX
  have hint : ∀ j, ∃ m : ℤ, c * d j = 2 * Real.pi * m := by
    intro j
    rw [hXU, exp_smul_unitary_mul_diagonal_mul_star hU,
      unitary_mul_mul_star_eq_one_iff hU] at hexp
    have hj := congrFun (congrFun hexp j) j
    simp only [diagonal_apply_eq, one_apply_eq] at hj
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hj
    refine ⟨m, ?_⟩
    have h2 : Complex.I * ((c * d j : ℝ) : ℂ) = Complex.I * ((2 * Real.pi * m : ℝ) : ℂ) := by
      rw [hm]
      push_cast
      ring
    have h3 := mul_left_cancel₀ Complex.I_ne_zero h2
    exact_mod_cast h3
  choose m hm using hint
  refine ⟨U, m, hU, ?_⟩
  have hd : ∀ j, d j = 2 * Real.pi / c * m j := by
    intro j
    have := hm j
    field_simp
    linarith
  rw [hXU]
  congr 3
  funext j
  rw [hd j]

/-- The diagonal matrix with entries `(2 π i / c) m_j`, for integers `m_j`, has
`exp (c X) = 1`. -/
theorem exp_smul_integral_diagonal {c : ℝ} (hc : 0 < c) (m : n → ℤ) :
    NormedSpace.exp (c • diagonal (fun j => Complex.I * ((2 * Real.pi / c * m j : ℝ) : ℂ))) =
      (1 : Matrix n n ℂ) := by
  have h1 : (1 : Matrix n n ℂ) ∈ unitaryGroup n ℂ := one_mem _
  have hX1 : diagonal (fun j => Complex.I * ((2 * Real.pi / c * m j : ℝ) : ℂ)) =
      (1 : Matrix n n ℂ) * diagonal (fun j => Complex.I * ((2 * Real.pi / c * m j : ℝ) : ℂ)) *
        star 1 := by
    simp
  rw [hX1, exp_smul_unitary_mul_diagonal_mul_star h1]
  simp only [Matrix.one_mul, star_one, Matrix.mul_one]
  rw [← diagonal_one]
  congr 1
  funext j
  rw [Complex.exp_eq_one_iff]
  refine ⟨m j, ?_⟩
  have : c * (2 * Real.pi / c * m j) = 2 * Real.pi * m j := by field_simp
  rw [this]
  push_cast
  ring

/-- Minus the trace of the square of the diagonal matrix with entries `i d_j`. -/
theorem neg_trace_mul_self_diagonal (d : n → ℝ) :
    -((diagonal (fun j => Complex.I * (d j : ℂ)) : Matrix n n ℂ) *
        diagonal (fun j => Complex.I * (d j : ℂ))).trace.re = ∑ j, d j ^ 2 := by
  have h1 : (1 : Matrix n n ℂ) ∈ unitaryGroup n ℂ := one_mem _
  have := neg_trace_mul_self_unitary_diagonal h1 d
  simpa using this

omit [Fintype n] in
/-- The diagonal matrix with real multiples of `i` as entries is skew-Hermitian. -/
theorem conjTranspose_diagonal_I_mul (d : n → ℝ) :
    (diagonal (fun j => Complex.I * (d j : ℂ)) : Matrix n n ℂ)ᴴ =
      -diagonal (fun j => Complex.I * (d j : ℂ)) := by
  rw [diagonal_conjTranspose, diagonal_neg]
  congr 1
  funext j
  simp

omit [Fintype n] in
/-- A diagonal matrix with a nonzero entry is not zero. -/
theorem diagonal_I_mul_ne_zero (d : n → ℝ) {a : n} (ha : d a ≠ 0) :
    (diagonal (fun j => Complex.I * (d j : ℂ)) : Matrix n n ℂ) ≠ 0 := by
  intro h0
  have : (diagonal (fun j => Complex.I * (d j : ℂ)) : Matrix n n ℂ) a a = 0 := by rw [h0]; rfl
  rw [diagonal_apply_eq] at this
  rcases mul_eq_zero.mp this with h | h
  · exact Complex.I_ne_zero h
  · exact ha (by exact_mod_cast h)

/-- The least value of `-tr (X * X)` among the nonzero skew-Hermitian matrices `X` of trace zero
with `exp (c X) = 1` is `2 (2 π / c) ^ 2`, for `c > 0` and matrices of size at least two. -/
theorem isLeast_neg_trace_sq_specialUnitaryGroup [Nontrivial n] {c : ℝ} (hc : 0 < c) :
    IsLeast {r : ℝ | ∃ X ∈ lieAlgebra (specialUnitaryGroup n ℂ), X ≠ 0 ∧
      NormedSpace.exp (c • X) = 1 ∧ r = -(X * X).trace.re} (2 * (2 * Real.pi / c) ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hne : (2 * Real.pi / c : ℝ) ≠ 0 := by positivity
  constructor
  · obtain ⟨a, b, hab⟩ := exists_pair_ne n
    let m : n → ℤ := fun j => if j = a then 1 else if j = b then -1 else 0
    have hma : m a = 1 := by simp [m]
    have hmsum : ∑ j, m j = 0 := by
      have : ∀ j, m j = (if j = a then 1 else 0) + (if j = b then -1 else 0) := by
        intro j
        by_cases hja : j = a
        · subst hja
          simp [m, hab]
        · by_cases hjb : j = b
          · subst hjb
            simp [m, hja]
          · simp [m, hja, hjb]
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    have hmsq : ∑ j, m j ^ 2 = 2 := by
      have : ∀ j, m j ^ 2 = (if j = a then 1 else 0) + (if j = b then 1 else 0) := by
        intro j
        by_cases hja : j = a
        · subst hja
          simp [m, hab]
        · by_cases hjb : j = b
          · subst hjb
            simp [m, hja]
          · simp [m, hja, hjb]
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    refine ⟨diagonal (fun j => Complex.I * ((2 * Real.pi / c * m j : ℝ) : ℂ)), ?_, ?_, ?_, ?_⟩
    · rw [mem_lieAlgebra_specialUnitaryGroup_iff]
      refine ⟨conjTranspose_diagonal_I_mul _, ?_⟩
      rw [trace_diagonal, ← Finset.mul_sum, ← Complex.ofReal_sum, ← Finset.mul_sum]
      have : ∑ j, (m j : ℝ) = 0 := by exact_mod_cast hmsum
      rw [this]
      simp
    · apply diagonal_I_mul_ne_zero _ (a := a)
      rw [hma]
      simpa using hne
    · exact exp_smul_integral_diagonal hc m
    · rw [neg_trace_mul_self_diagonal]
      have : ∑ j, (2 * Real.pi / c * (m j : ℝ)) ^ 2 =
          (2 * Real.pi / c) ^ 2 * ((∑ j, m j ^ 2 : ℤ) : ℝ) := by
        push_cast
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hmsq]
      push_cast
      ring
  · rintro r ⟨X, hX, hX0, hexp, rfl⟩
    rw [mem_lieAlgebra_specialUnitaryGroup_iff] at hX
    obtain ⟨U, m, hU, hXU⟩ := exists_integral_diagonal_of_exp_eq_one hc hX.1 hexp
    have hmsum : ∑ j, m j = 0 := by
      have h : X.trace = Complex.I * ((∑ j, (2 * Real.pi / c * m j) : ℝ) : ℂ) := by
        rw [hXU, trace_unitary_diagonal hU]
      rw [hX.2, ← Finset.mul_sum] at h
      have h' : ((2 * Real.pi / c * ∑ j, (m j : ℝ) : ℝ) : ℂ) = 0 := by
        rcases mul_eq_zero.mp h.symm with h | h
        · exact absurd h Complex.I_ne_zero
        · exact h
      have h'' : (2 * Real.pi / c * ∑ j, (m j : ℝ) : ℝ) = 0 := by exact_mod_cast h'
      have h2 : ∑ j, (m j : ℝ) = 0 := by
        rcases mul_eq_zero.mp h'' with h | h
        · exact absurd h hne
        · exact h
      exact_mod_cast h2
    have hm0 : ∃ j₀, m j₀ ≠ 0 := by
      by_contra h
      have h : ∀ j, m j = 0 := fun j => by
        by_contra hne
        exact h ⟨j, hne⟩
      apply hX0
      rw [hXU]
      have : (diagonal fun j => Complex.I * ((2 * Real.pi / c * m j : ℝ) : ℂ)) =
          (0 : Matrix n n ℂ) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [h]
        · simp [hij]
      rw [this]
      simp
    obtain ⟨j₀, hj₀⟩ := hm0
    have hge := two_le_sum_sq_of_sum_eq_zero m hmsum hj₀
    rw [hXU, neg_trace_mul_self_unitary_diagonal hU]
    have hsq : ∑ j, (2 * Real.pi / c * (m j : ℝ)) ^ 2 =
        (2 * Real.pi / c) ^ 2 * ((∑ j, m j ^ 2 : ℤ) : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsq]
    have hge' : (2 : ℝ) ≤ ((∑ j, m j ^ 2 : ℤ) : ℝ) := by exact_mod_cast hge
    have hpos : 0 ≤ (2 * Real.pi / c) ^ 2 := sq_nonneg _
    nlinarith

/-! ### Block diagonal groups with equal blocks -/

section BlockDiagonal

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The exponential of a block diagonal matrix with equal blocks. -/
theorem exp_smul_blockDiagonal_const (t : ℝ) (X : Matrix n n ℂ) :
    NormedSpace.exp (t • blockDiagonal fun _ : m => X) =
      blockDiagonal fun _ : m => NormedSpace.exp (t • X) := by
  let D : Matrix n n ℂ →+* Matrix (n × m) (n × m) ℂ :=
    (blockDiagonalRingHom n m ℂ).comp (Pi.constRingHom m (Matrix n n ℂ))
  let Dl : Matrix n n ℂ →ₗ[ℝ] Matrix (n × m) (n × m) ℂ :=
    { toFun := fun X => blockDiagonal fun _ : m => X
      map_add' := fun X Y => by
        rw [← blockDiagonal_add]
        rfl
      map_smul' := fun c X => by
        rw [RingHom.id_apply, ← blockDiagonal_smul]
        rfl }
  have hD : Continuous D := Dl.continuous_of_finiteDimensional
  have h := map_exp_of_mem_ball (𝕂 := ℂ) D hD (t • X)
    ((expSeries_radius_eq_top ℂ (Matrix n n ℂ)).symm ▸ edist_lt_top _ _)
  have h1 : D (NormedSpace.exp (t • X)) = blockDiagonal fun _ : m => NormedSpace.exp (t • X) :=
    rfl
  have h2 : D (t • X) = t • blockDiagonal fun _ : m => X := by
    show (blockDiagonal fun _ : m => t • X) = t • blockDiagonal fun _ : m => X
    rw [← blockDiagonal_smul]
    rfl
  rw [← h2, ← h, h1]

/-- The Lie algebra of the group of block diagonal matrices with `m` equal blocks in `G`
consists of the block diagonal matrices with `m` equal blocks in the Lie algebra of `G`. -/
theorem lieAlgebra_blockDiagonal_const [Nonempty m] (G : Submonoid (Matrix n n ℂ))
    (G' : Submonoid (Matrix (n × m) (n × m) ℂ))
    (hG' : ∀ Z, Z ∈ G' ↔ ∃ g ∈ G, Z = blockDiagonal fun _ : m => g) :
    lieAlgebra G' = (fun X : Matrix n n ℂ => blockDiagonal fun _ : m => X) '' lieAlgebra G := by
  obtain ⟨k₀⟩ := ‹Nonempty m›
  ext Y
  constructor
  · intro hY
    -- the linear map measuring the failure of being block diagonal with equal blocks
    let L : Matrix (n × m) (n × m) ℂ →ₗ[ℝ] Matrix (n × m) (n × m) ℂ :=
      { toFun := fun Z => Z - blockDiagonal fun _ : m => blockDiag Z k₀
        map_add' := by
          intro Z W
          have : (fun _ : m => blockDiag (Z + W) k₀) =
              (fun _ : m => blockDiag Z k₀) + fun _ : m => blockDiag W k₀ := by
            funext k
            ext i j
            simp [blockDiag]
          rw [this, blockDiagonal_add]
          abel
        map_smul' := by
          intro c Z
          have : (fun _ : m => blockDiag (c • Z) k₀) = c • fun _ : m => blockDiag Z k₀ := by
            funext k
            ext i j
            simp [blockDiag]
          rw [this, blockDiagonal_smul]
          simp [smul_sub] }
    have hL0 : ∀ t : ℝ, L (NormedSpace.exp (t • Y)) = 0 := by
      intro t
      obtain ⟨g, -, hg⟩ := (hG' _).1 (hY t)
      show NormedSpace.exp (t • Y) -
        blockDiagonal (fun _ : m => blockDiag (NormedSpace.exp (t • Y)) k₀) = 0
      rw [hg]
      have : (fun _ : m => blockDiag (blockDiagonal fun _ : m => g) k₀) = fun _ : m => g := by
        funext k
        ext i j
        simp [blockDiag]
      rw [this, sub_self]
    have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Y)) Y 0 := by
      have := hasDerivAt_exp_smul_const (𝕂 := ℝ) Y (0 : ℝ)
      simpa using this
    have hd2 : HasDerivAt (fun t : ℝ => L (NormedSpace.exp (t • Y))) (L Y) 0 :=
      (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    have hd3 : HasDerivAt (fun t : ℝ => L (NormedSpace.exp (t • Y))) 0 0 := by
      have : (fun t : ℝ => L (NormedSpace.exp (t • Y))) = fun _ => 0 := funext hL0
      rw [this]
      exact hasDerivAt_const _ _
    have hLY : L Y = 0 := hd2.unique hd3
    have hY' : Y = blockDiagonal fun _ : m => blockDiag Y k₀ := sub_eq_zero.1 hLY
    refine ⟨blockDiag Y k₀, ?_, hY'.symm⟩
    intro t
    obtain ⟨g, hgG, hg⟩ := (hG' _).1 (hY t)
    rw [hY', exp_smul_blockDiagonal_const] at hg
    have := congrFun (blockDiagonal_injective hg) k₀
    rw [this]
    exact hgG
  · rintro ⟨X, hX, rfl⟩
    intro t
    rw [exp_smul_blockDiagonal_const]
    exact (hG' _).2 ⟨_, hX t, rfl⟩

end BlockDiagonal

end Gauge
