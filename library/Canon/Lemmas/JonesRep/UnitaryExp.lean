import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Special unitary matrices are exponentials

Every unitary complex matrix `u` is `U * D * star U` with `U` unitary and `D` diagonal with
entries `exp (i θ j)` (`exists_unitary_diagonalization`). For this a phase `w` of modulus one
is chosen such that `w • u` has no eigenvalue `-1`; then `w • u = exp (i h)` for a Hermitian
matrix `h` (`exists_isHermitian_exp_eq`, from the continuous functional calculus), and `h` is
diagonalized by the spectral theorem for Hermitian matrices.

If `det u = 1` the angles `θ j` add up to a multiple of `2π`, which is moved into one of them.
So `u` is the exponential of a skew-Hermitian matrix of trace zero
(`exists_exp_eq_of_mem_specialUnitaryGroup`), and a `k`-th power of a special unitary matrix for
every `k ≥ 1` (`exists_pow_eq_of_mem_specialUnitaryGroup`).
-/

open NormedSpace Matrix

namespace JonesRep

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section L2

open scoped Matrix.Norms.L2Operator

/-- A unitary complex matrix without the eigenvalue `-1` is `exp (i h)` for a Hermitian matrix
`h`. -/
theorem exists_isHermitian_exp_eq {u : Matrix ι ι ℂ} (hu : u ∈ Matrix.unitaryGroup ι ℂ)
    (h1 : -1 ∉ spectrum ℂ u) :
    ∃ h : Matrix ι ι ℂ, h.IsHermitian ∧ u = exp (Complex.I • h) := by
  have hlt : ‖u - 1‖ < 2 := (Unitary.norm_sub_one_lt_two_iff hu).2 h1
  have h2 := expUnitary_argSelfAdjoint (u := ⟨u, hu⟩) hlt
  refine ⟨(Unitary.argSelfAdjoint ⟨u, hu⟩ : Matrix ι ι ℂ),
    (Unitary.argSelfAdjoint ⟨u, hu⟩).2, ?_⟩
  have h3 := congrArg Subtype.val h2
  simpa using h3.symm

end L2

/-- The exponential of a matrix conjugated by a unitary matrix. -/
theorem exp_unitary_conj {U : Matrix ι ι ℂ} (hU : U * star U = 1) (A : Matrix ι ι ℂ) :
    exp (U * A * star U) = U * exp A * star U := by
  have hinv : U⁻¹ = star U := Matrix.inv_eq_right_inv hU
  have hunit : IsUnit U :=
    (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hU)
  rw [← hinv]
  exact Matrix.exp_conj U A hunit

/-- The exponential of a diagonal complex matrix. -/
theorem exp_diagonal_complex (v : ι → ℂ) :
    exp (diagonal v) = diagonal fun j => Complex.exp (v j) := by
  rw [Matrix.exp_diagonal, Pi.exp_def]
  simp [Complex.exp_eq_exp_ℂ]

/-- Every unitary complex matrix is conjugate, by a unitary matrix, to a diagonal matrix with
entries `exp (i θ j)`, `θ j` real. -/
theorem exists_unitary_diagonalization {u : Matrix ι ι ℂ}
    (hu : u ∈ Matrix.unitaryGroup ι ℂ) :
    ∃ (U : Matrix ι ι ℂ) (θ : ι → ℝ), U * star U = 1 ∧ star U * U = 1 ∧
      u = U * diagonal (fun j => Complex.exp (θ j * Complex.I)) * star U := by
  -- a point `exp (i t₀)` of the unit circle outside the spectrum of `u`
  have hinf : ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Ioo 0 1).Infinite := by
    refine (Set.Ioo_infinite zero_lt_one).image ?_
    intro s hs t ht hst
    have h := Complex.exp_inj_of_neg_pi_lt_of_le_pi (x := s * Complex.I) (y := t * Complex.I)
      (by simp; linarith [Real.pi_pos, hs.1]) (by simp; linarith [Real.two_le_pi, hs.2])
      (by simp; linarith [Real.pi_pos, ht.1]) (by simp; linarith [Real.two_le_pi, ht.2]) hst
    simpa using h
  obtain ⟨z, ⟨t₀, -, rfl⟩, hz⟩ := hinf.exists_notMem_finite (Matrix.finite_spectrum u)
  dsimp only at hz
  -- the phase `w = exp (i (π - t₀))`, for which `w • u` has no eigenvalue `-1`
  set φ : ℝ := Real.pi - t₀ with hφ
  set w : ℂ := Complex.exp (φ * Complex.I) with hw
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hwz : w * Complex.exp (t₀ * Complex.I) = -1 := by
    rw [hw, ← Complex.exp_add, hφ, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    ring
  have hww : w * star w = 1 := by
    rw [hw, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp
  have hwu : w • u ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff] at hu ⊢
    rw [star_smul, smul_mul_smul_comm, hu, hww, one_smul]
  have hspec : -1 ∉ spectrum ℂ (w • u) := by
    intro hmem
    apply hz
    have h := spectrum.smul_mem_smul_iff (a := u) (s := Complex.exp (t₀ * Complex.I))
      (r := Units.mk0 w hw0)
    rw [← h]
    simpa [Units.smul_def, hwz] using hmem
  obtain ⟨h, hh, hexp⟩ := exists_isHermitian_exp_eq hwu hspec
  -- the spectral theorem for `h`
  set U : Matrix ι ι ℂ := (hh.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUU' : star U * U = 1 := Unitary.coe_star_mul_self _
  have hsp : h = U * diagonal (fun j => ((hh.eigenvalues j : ℝ) : ℂ)) * star U := by
    have h3 := hh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h3
    exact h3
  refine ⟨U, fun j => hh.eigenvalues j - φ, hUU, hUU', ?_⟩
  have h1 : u = w⁻¹ • exp (Complex.I • h) := by
    rw [← hexp, smul_smul, inv_mul_cancel₀ hw0, one_smul]
  have h2 : Complex.I • h =
      U * diagonal (fun j => Complex.I * ((hh.eigenvalues j : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hsp]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  rw [h1, h2, exp_unitary_conj hUU, exp_diagonal_complex, ← Matrix.smul_mul, ← Matrix.mul_smul,
    ← Matrix.diagonal_smul]
  congr 3
  funext j
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hw, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Every special unitary complex matrix is the exponential of a skew-Hermitian matrix of trace
zero. -/
theorem exists_exp_eq_of_mem_specialUnitaryGroup {u : Matrix ι ι ℂ}
    (hu : u ∈ Matrix.specialUnitaryGroup ι ℂ) :
    ∃ X : Matrix ι ι ℂ, Xᴴ = -X ∧ X.trace = 0 ∧ u = exp X := by
  obtain ⟨hu1, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.1 hu
  obtain ⟨U, θ, hUU, hUU', rfl⟩ := exists_unitary_diagonalization hu1
  -- the determinant is the product of the diagonal entries
  have hprod : ∏ j, Complex.exp (θ j * Complex.I) = 1 := by
    rw [det_mul, det_mul, mul_right_comm, ← det_mul, hUU, det_one, one_mul, det_diagonal] at hdet
    exact hdet
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∑ j, θ j = n * (2 * Real.pi) := by
    rw [← Complex.exp_sum] at hprod
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hprod
    refine ⟨n, ?_⟩
    have h : ((∑ j, θ j : ℝ) : ℂ) * Complex.I =
        ((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast
      rw [Finset.sum_mul, hn]
      ring
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j₀⟩⟩
  · exact ⟨0, by simp, by simp, Subsingleton.elim _ _⟩
  -- one angle is changed by a multiple of `2π` so that the angles add up to zero
  let θ' : ι → ℝ := fun j => θ j - if j = j₀ then n * (2 * Real.pi) else 0
  have hsum : ∑ j, θ' j = 0 := by
    simp [θ', Finset.sum_sub_distrib, hn]
  have hexp : ∀ j, Complex.exp (θ' j * Complex.I) = Complex.exp (θ j * Complex.I) := by
    intro j
    by_cases hj : j = j₀
    · simp only [θ', hj, if_true]
      push_cast
      rw [sub_mul, Complex.exp_sub, show (n : ℂ) * (2 * Real.pi) * Complex.I =
        n * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I, div_one]
    · simp [θ', hj]
  refine ⟨U * diagonal (fun j => (θ' j : ℂ) * Complex.I) * star U, ?_, ?_, ?_⟩
  · have hD : (diagonal fun j => (θ' j : ℂ) * Complex.I)ᴴ =
        -diagonal fun j => (θ' j : ℂ) * Complex.I := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij, Ne.symm hij]
    rw [conjTranspose_mul, conjTranspose_mul, hD, ← star_eq_conjTranspose, star_star,
      ← star_eq_conjTranspose U, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · rw [trace_mul_cycle, hUU', Matrix.one_mul, trace_diagonal, ← Finset.sum_mul]
    rw [show (∑ j, (θ' j : ℂ)) = ((∑ j, θ' j : ℝ) : ℂ) by push_cast; rfl, hsum]
    simp
  · rw [exp_unitary_conj hUU, exp_diagonal_complex]
    simp only [hexp]

/-- Every special unitary complex matrix is a `k`-th power of a special unitary matrix,
`k ≥ 1`. -/
theorem exists_pow_eq_of_mem_specialUnitaryGroup {u : Matrix ι ι ℂ}
    (hu : u ∈ Matrix.specialUnitaryGroup ι ℂ) {k : ℕ} (hk : k ≠ 0) :
    ∃ v ∈ Matrix.specialUnitaryGroup ι ℂ, v ^ k = u := by
  obtain ⟨X, hX, hX0, rfl⟩ := exists_exp_eq_of_mem_specialUnitaryGroup hu
  obtain ⟨h, hdef⟩ : ∃ h : Matrix ι ι ℂ, h = -Complex.I • X := ⟨_, rfl⟩
  have hh : h.IsHermitian := by
    rw [hdef, Matrix.IsHermitian, conjTranspose_smul, hX]
    simp
  have hXh : X = Complex.I • h := by
    rw [hdef, smul_smul]
    simp
  set U : Matrix ι ι ℂ := (hh.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUU' : star U * U = 1 := Unitary.coe_star_mul_self _
  have hsp : h = U * diagonal (fun j => ((hh.eigenvalues j : ℝ) : ℂ)) * star U := by
    have h3 := hh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h3
    exact h3
  have hX' : Complex.I • h =
      U * diagonal (fun j => Complex.I * ((hh.eigenvalues j : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hsp]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  have hsum : ∑ j, hh.eigenvalues j = 0 := by
    have h1 : h.trace = 0 := by rw [hdef, trace_smul, hX0, smul_zero]
    rw [hsp, trace_mul_cycle, hUU', Matrix.one_mul, trace_diagonal] at h1
    exact_mod_cast h1
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  set D : Matrix ι ι ℂ :=
    diagonal fun j => Complex.exp (Complex.I * ((hh.eigenvalues j : ℝ) : ℂ) / k) with hD
  have hpow : ∀ m : ℕ, (U * D * star U) ^ m = U * D ^ m * star U := by
    intro m
    induction m with
    | zero => simp [hUU]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      calc U * D ^ m * star U * (U * D * star U)
          = U * D ^ m * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
        _ = U * (D ^ m * D) * star U := by rw [hUU', Matrix.mul_one, Matrix.mul_assoc U]
  refine ⟨U * D * star U, ?_, ?_⟩
  · rw [Matrix.mem_specialUnitaryGroup_iff]
    constructor
    · rw [Matrix.mem_unitaryGroup_iff]
      have hDD : D * star D = 1 := by
        rw [hD, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
          ← diagonal_one]
        congr 1
        funext j
        simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        rw [← Complex.exp_zero]
        congr 1
        simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast]
        ring
      calc U * D * star U * star (U * D * star U)
          = U * (D * (star U * U) * star D) * star U := by
            simp only [star_mul, star_star, Matrix.mul_assoc]
        _ = 1 := by rw [hUU', Matrix.mul_one, hDD, Matrix.mul_one, hUU]
    · rw [det_mul, det_mul, mul_right_comm, ← det_mul, hUU, det_one, one_mul, hD, det_diagonal,
        ← Complex.exp_sum, ← Finset.sum_div, ← Finset.mul_sum]
      rw [show (∑ j, ((hh.eigenvalues j : ℝ) : ℂ)) = ((∑ j, hh.eigenvalues j : ℝ) : ℂ) by
        push_cast; rfl, hsum]
      simp
  · rw [hpow, hD, diagonal_pow, hXh, hX', exp_unitary_conj hUU, exp_diagonal_complex]
    congr 3
    funext j
    simp only [Pi.pow_apply]
    rw [← Complex.exp_nat_mul]
    congr 1
    field_simp

end JonesRep
