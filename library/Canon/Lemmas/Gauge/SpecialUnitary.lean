/-
The Lie algebra of the special unitary group.
-/
import Canon.Lemmas.Gauge.SkewHermitian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Canon.Gauge.Connection

/-!
# The Lie algebra of `SU(n)`

* `Gauge.mem_lieAlgebra_specialUnitaryGroup_iff`: the Lie algebra of `SU(n)`, in the sense of
  `Gauge.lieAlgebra`, consists of the skew-Hermitian matrices of trace zero.
-/

open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

namespace Gauge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The exponential of a real multiple of a unitary conjugate of a purely imaginary diagonal
matrix. -/
theorem exp_smul_unitary_mul_diagonal_mul_star {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (d : n → ℝ) (s : ℝ) :
    NormedSpace.exp (s • (U * diagonal (fun j => Complex.I * (d j : ℂ)) * star U)) =
      U * diagonal (fun j => Complex.exp (Complex.I * ((s * d j : ℝ) : ℂ))) * star U := by
  have h1 : s • (U * diagonal (fun j => Complex.I * (d j : ℂ)) * star U) =
      U * diagonal (fun j => Complex.I * ((s * d j : ℝ) : ℂ)) * star U := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Complex.real_smul]
      ring
    · simp [hij]
  rw [h1, exp_unitary_mul_diagonal_mul_star hU]

/-- A diagonal matrix with entries of modulus one is unitary. -/
theorem diagonal_exp_mem_unitaryGroup (v : n → ℝ) :
    diagonal (fun j => Complex.exp (Complex.I * (v j : ℂ))) ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  rw [← diagonal_one]
  congr 1
  funext j
  simp only [Pi.star_apply, RCLike.star_def]
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp

/-- If `exp (t X)` is unitary for every real `t`, then `X` is skew-Hermitian. -/
theorem conjTranspose_eq_neg_of_forall_exp_mem_unitaryGroup {X : Matrix n n ℂ}
    (hX : ∀ t : ℝ, NormedSpace.exp (t • X) ∈ unitaryGroup n ℂ) : Xᴴ = -X := by
  have hfg : ∀ t : ℝ, NormedSpace.exp (t • Xᴴ) = NormedSpace.exp (t • (-X)) := by
    intro t
    have h1 : star (NormedSpace.exp (t • X)) * NormedSpace.exp (t • X) = 1 :=
      mem_unitaryGroup_iff'.mp (hX t)
    have h2 : star (NormedSpace.exp (t • X)) = NormedSpace.exp (t • Xᴴ) := by
      rw [star_eq_conjTranspose, ← Matrix.exp_conjTranspose, conjTranspose_smul]
      simp
    have h3 : NormedSpace.exp (t • (-X)) * NormedSpace.exp (t • X) = 1 := by
      rw [← Matrix.exp_add_of_commute]
      · simp
      · exact ((Commute.refl X).neg_left.smul_left t).smul_right t
    rw [h2] at h1
    have hunit : IsUnit (NormedSpace.exp (t • X)) := Matrix.isUnit_exp _
    exact hunit.mul_left_injective (h1.trans h3.symm)
  have hf : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Xᴴ)) Xᴴ 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) Xᴴ (0 : ℝ)
  have hg : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (-X))) (-X) 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) (0 : ℝ)
  have hfg' : (fun t : ℝ => NormedSpace.exp (t • Xᴴ)) =
      fun t : ℝ => NormedSpace.exp (t • (-X)) := funext hfg
  rw [hfg'] at hf
  exact hf.unique hg

/-- The Lie algebra of the unitary group: a matrix `X` has `exp (t X)` in `U(n)` for every real
`t` exactly when `X` is skew-Hermitian. -/
theorem mem_lieAlgebra_unitaryGroup_iff (X : Matrix n n ℂ) :
    X ∈ lieAlgebra (unitaryGroup n ℂ) ↔ Xᴴ = -X := by
  constructor
  · intro hX
    exact conjTranspose_eq_neg_of_forall_exp_mem_unitaryGroup hX
  · intro hskew t
    obtain ⟨U, d, hU, hXU⟩ := exists_unitary_diagonal_of_skewHermitian hskew
    rw [hXU, exp_smul_unitary_mul_diagonal_mul_star hU]
    have hstar : star U ∈ unitaryGroup n ℂ :=
      mem_unitaryGroup_iff.mpr (by rw [star_star]; exact mem_unitaryGroup_iff'.mp hU)
    exact mul_mem (mul_mem hU (diagonal_exp_mem_unitaryGroup _)) hstar

/-- The Lie algebra of the special unitary group: a matrix `X` has `exp (t X)` in `SU(n)` for
every real `t` exactly when `X` is skew-Hermitian of trace zero. -/
theorem mem_lieAlgebra_specialUnitaryGroup_iff (X : Matrix n n ℂ) :
    X ∈ lieAlgebra (specialUnitaryGroup n ℂ) ↔ Xᴴ = -X ∧ X.trace = 0 := by
  constructor
  · intro hX
    have hskew : Xᴴ = -X :=
      conjTranspose_eq_neg_of_forall_exp_mem_unitaryGroup
        fun t => (mem_specialUnitaryGroup_iff.mp (hX t)).1
    refine ⟨hskew, ?_⟩
    obtain ⟨U, d, hU, hXU⟩ := exists_unitary_diagonal_of_skewHermitian hskew
    have htr : X.trace = Complex.I * ((∑ j, d j : ℝ) : ℂ) := by
      rw [hXU, trace_unitary_mul_mul_star hU, trace_diagonal, Complex.ofReal_sum, Finset.mul_sum]
    rw [htr]
    by_contra hne
    have hs : (∑ j, d j) ≠ 0 := by
      intro h0
      apply hne
      rw [h0]
      simp
    have hdet := (mem_specialUnitaryGroup_iff.mp (hX (Real.pi / ∑ j, d j))).2
    rw [hXU, exp_smul_unitary_mul_diagonal_mul_star hU, det_unitary_mul_mul_star hU,
      det_diagonal, ← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum,
      ← Finset.mul_sum, div_mul_cancel₀ _ hs] at hdet
    rw [mul_comm, Complex.exp_pi_mul_I] at hdet
    norm_num at hdet
  · rintro ⟨hskew, htr⟩ t
    obtain ⟨U, d, hU, hXU⟩ := exists_unitary_diagonal_of_skewHermitian hskew
    have hsum : (∑ j, d j) = 0 := by
      have h : X.trace = Complex.I * ((∑ j, d j : ℝ) : ℂ) := by
        rw [hXU, trace_unitary_mul_mul_star hU, trace_diagonal, Complex.ofReal_sum,
          Finset.mul_sum]
      rw [htr] at h
      have h' : ((∑ j, d j : ℝ) : ℂ) = 0 := by
        rcases mul_eq_zero.mp h.symm with h | h
        · exact absurd h Complex.I_ne_zero
        · exact h
      exact_mod_cast h'
    rw [hXU, exp_smul_unitary_mul_diagonal_mul_star hU, mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · have hstar : star U ∈ unitaryGroup n ℂ :=
        mem_unitaryGroup_iff.mpr (by rw [star_star]; exact mem_unitaryGroup_iff'.mp hU)
      exact mul_mem (mul_mem hU (diagonal_exp_mem_unitaryGroup _)) hstar
    · rw [det_unitary_mul_mul_star hU, det_diagonal, ← Complex.exp_sum, ← Finset.mul_sum,
        ← Complex.ofReal_sum, ← Finset.mul_sum, hsum]
      simp

/-- The Lie algebra of the trivial group is zero. -/
theorem lieAlgebra_bot (n : Type*) [Fintype n] [DecidableEq n] :
    lieAlgebra (⊥ : Submonoid (Matrix n n ℂ)) = {0} := by
  ext X
  constructor
  · intro hX
    have hconst : (fun t : ℝ => NormedSpace.exp (t • X)) = fun _ => (1 : Matrix n n ℂ) :=
      funext fun t => Submonoid.mem_bot.mp (hX t)
    have hf : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
      simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
    rw [hconst] at hf
    exact hf.unique (hasDerivAt_const (0 : ℝ) (1 : Matrix n n ℂ))
  · rintro rfl t
    simp

end Gauge
