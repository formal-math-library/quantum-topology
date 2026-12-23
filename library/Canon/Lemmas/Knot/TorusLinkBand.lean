/-
The bands in the 3-sphere bounded by the torus links `T(2, n)`.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The band of a torus link on two strands

The torus link `T(2, n)` consists of the points `(z₁, z₂)` of the 3-sphere with `|z₁| = |z₂|` for
which `z₁²` is a positive multiple of `z₂ⁿ`.  The points with `|z₁| ≤ |z₂|` and the same condition
make up a band with `n` half twists, whose core is the circle `z₁ = 0` and whose boundary is
`T(2, n)`.

## Main definitions and results

* `Knot.torusLinkBand`: the band of `T(2, n)`.
* `Knot.mem_torusLinkBand_iff`: the points of the band in terms of moduli and arguments.
-/

open Metric Real

namespace Knot

/-- The band with `n` half twists in the 3-sphere bounded by the torus link `T(2, n)`: the points
`(z₁, z₂)` with `|z₁| ≤ |z₂|` for which `z₁²` is a non-negative multiple of `z₂ⁿ`. -/
def torusLinkBand (n : ℕ) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | x.1 0 ^ 2 + x.1 1 ^ 2 ≤ x.1 2 ^ 2 + x.1 3 ^ 2 ∧
    ∃ r : ℝ, 0 ≤ r ∧ (⟨x.1 0, x.1 1⟩ : ℂ) ^ 2 = r * (⟨x.1 2, x.1 3⟩ : ℂ) ^ n}

/-- The point with coordinates `A e^{iα}` and `B e^{iβ}`, both different from zero, lies in the band
exactly when `A ≤ B` and `2α - nβ` is a multiple of `2π`. -/
theorem mem_torusLinkBand_iff {n : ℕ} {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {A B α β : ℝ}
    (hA : 0 < A) (hB : 0 < B) (h₁ : (⟨x.1 0, x.1 1⟩ : ℂ) = A * Complex.exp (α * Complex.I))
    (h₂ : (⟨x.1 2, x.1 3⟩ : ℂ) = B * Complex.exp (β * Complex.I)) :
    x ∈ torusLinkBand n ↔ A ≤ B ∧ cos (2 * α - n * β) = 1 := by
  have hsq : ∀ a b : ℝ, a ^ 2 + b ^ 2 = ‖(⟨a, b⟩ : ℂ)‖ ^ 2 := fun a b => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hexp : Complex.exp (α * Complex.I) ^ 2 =
      Complex.exp (β * Complex.I) ^ n * Complex.exp (((2 * α - n * β : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have he := pow_ne_zero n (Complex.exp_ne_zero (β * Complex.I))
  show (_ ∧ _) ↔ _
  rw [hsq, hsq, h₁, h₂, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_exp_ofReal_mul_I, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hA.le, Real.norm_of_nonneg hB.le, sq_le_sq₀ hA.le hB.le, mul_pow, mul_pow,
    hexp]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨A ^ 2 / B ^ n, by positivity, ?_⟩⟩
  · rintro ⟨r, hr, h⟩
    have h3 : ((A ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * α - n * β : ℝ) : ℂ) * Complex.I) =
        ((r * B ^ n : ℝ) : ℂ) := by
      refine mul_left_cancel₀ he ?_
      push_cast at h ⊢
      linear_combination h
    have h4 : A ^ 2 = r * B ^ n := by
      have h5 := congrArg norm h3
      rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h5
    have h5 := congrArg Complex.re h3
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, ← h4] at h5
    exact (mul_eq_left₀ (by positivity)).1 h5
  · obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 h
    have h3 : Complex.exp (((2 * α - n * β : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← hm]
      exact Complex.exp_eq_one_iff.2 ⟨m, by push_cast; ring⟩
    have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
    rw [h3]
    push_cast
    field_simp

end Knot
