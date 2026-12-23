import Canon.Lemmas.GaussSum.KirbySum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Gaussian phases and quadratic Gauss sums

The Gaussian phase `g_L(t) = exp (-π i t² / L)` of an integer `t` is periodic in `t` with period
`L` when `L` is even; its sum over a period is a quadratic Gauss sum.  These are the building
blocks of the value of the coloured Jones polynomial of a torus knot at a root of unity.

## Main definitions

* `GaussSum.chirp L t`: the phase `exp (-π i t² / L)`.
* `GaussSum.chirpSum L`: the Gauss sum `∑_{t < L} exp (-π i t² / L)`.
* `GaussSum.boundarySum m M N`: the alternating sum
  `∑_{u < m N} (m N - u) (-1)^u exp (-π i u² / (M N)) - m N / 2`, which appears when a window of
  summation of length `M N` is shifted by `m N`.

## Main results

* `GaussSum.chirp_add`: the addition formula `g(s + d) = g(s) g(d) exp (-2π i s d / L)`.
* `GaussSum.chirp_add_int_mul`: for even `L` the phase has period `L`.
* `GaussSum.norm_chirp`: the phase has modulus `1`.
* `GaussSum.norm_chirpSum`: for even `L` the Gauss sum has modulus `√L`.
-/

open Complex

noncomputable section

namespace GaussSum

/-- The Gaussian phase `g_L(t) = exp (-π i t² / L)`. -/
def chirp (L : ℕ) (t : ℤ) : ℂ :=
  Complex.exp (-(Real.pi * Complex.I * (t : ℂ) ^ 2 / L))

/-- The quadratic Gauss sum `Γ_L = ∑_{t < L} exp (-π i t² / L)`. -/
def chirpSum (L : ℕ) : ℂ :=
  ∑ t ∈ Finset.range L, chirp L t

/-- The boundary sum `V(m, M, N) = ∑_{u < m N} (m N - u) (-1)^u exp (-π i u² / (M N)) - m N / 2`. -/
def boundarySum (m M N : ℕ) : ℂ :=
  ∑ u ∈ Finset.range (m * N), ((m * N : ℕ) - (u : ℂ)) * (-1) ^ u * chirp (M * N) u -
    (m * N : ℕ) / 2

/-- The phase of `0` is `1`. -/
theorem chirp_zero (L : ℕ) : chirp L 0 = 1 := by
  simp [chirp]

/-- The phase is an even function. -/
theorem chirp_neg (L : ℕ) (t : ℤ) : chirp L (-t) = chirp L t := by
  simp [chirp]

/-- The phase never vanishes. -/
theorem chirp_ne_zero (L : ℕ) (t : ℤ) : chirp L t ≠ 0 :=
  Complex.exp_ne_zero _

/-- The phase has modulus `1`. -/
theorem norm_chirp (L : ℕ) (t : ℤ) : ‖chirp L t‖ = 1 := by
  have h : -(Real.pi * Complex.I * (t : ℂ) ^ 2 / L) =
      ((-(Real.pi * (t : ℝ) ^ 2 / L) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [chirp, h, Complex.norm_exp_ofReal_mul_I]

/-- The addition formula for the phase: `g(s + d) = g(s) g(d) exp (-2π i s d / L)`. -/
theorem chirp_add (L : ℕ) (s d : ℤ) :
    chirp L (s + d) = chirp L s * chirp L d *
      Complex.exp (-(2 * Real.pi * Complex.I * (s : ℂ) * d / L)) := by
  rw [chirp, chirp, chirp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- For even `L` the phase is periodic with period `L`. -/
theorem chirp_add_int_mul {L : ℕ} (hL : Even L) (t k : ℤ) :
    chirp L (t + k * L) = chirp L t := by
  rcases Nat.eq_zero_or_pos L with h0 | hpos
  · subst h0
    simp
  obtain ⟨r, hr⟩ := hL
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
  rw [chirp_add, mul_assoc]
  have h1 : chirp L (k * L) * Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) * (k * L : ℤ) / L)) =
      1 := by
    rw [chirp, ← Complex.exp_add, Complex.exp_eq_one_iff]
    refine ⟨-(k ^ 2 * r + t * k), ?_⟩
    have hr' : (L : ℂ) = 2 * r := by
      rw [hr]
      push_cast
      ring
    push_cast
    field_simp
    rw [hr']
    ring
  rw [h1, mul_one]

/-- For even `L` the phase is periodic with period `L`. -/
theorem chirp_add_self {L : ℕ} (hL : Even L) (t : ℤ) : chirp L (t + L) = chirp L t := by
  simpa using chirp_add_int_mul hL t 1

/-- The sum of the `L`-th roots of unity `exp (-2π i s d / L)` over `s < L` vanishes for
`0 < d < L`. -/
theorem sum_exp_neg_two_pi_mul_div {L d : ℕ} (hd : 0 < d) (hdL : d < L) :
    ∑ s ∈ Finset.range L, Complex.exp (-(2 * Real.pi * Complex.I * (s : ℂ) * d / L)) = 0 := by
  have hζ := Complex.isPrimitiveRoot_exp L (by omega)
  set ω : ℂ := (Complex.exp (2 * Real.pi * Complex.I / L) ^ d)⁻¹ with hω
  have h1 : ∀ s : ℕ, Complex.exp (-(2 * Real.pi * Complex.I * (s : ℂ) * d / L)) = ω ^ s := by
    intro s
    rw [hω, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hne : ω ≠ 1 := by
    rw [hω, Ne, inv_eq_one]
    exact hζ.pow_ne_one_of_pos_of_lt hd.ne' hdL
  have hpow : ω ^ L = 1 := by
    rw [hω, inv_pow, ← pow_mul, Nat.mul_comm d L, pow_mul, hζ.pow_eq_one, one_pow, inv_one]
  simp_rw [h1]
  rw [geom_sum_eq hne, hpow, sub_self, zero_div]

/-- The conjugate of a phase times a shifted phase:
`conj g(s) · g(s + d) = g(d) exp (-2π i s d / L)`. -/
theorem conj_chirp_mul_chirp_add (L : ℕ) (s d : ℤ) :
    (starRingEnd ℂ) (chirp L s) * chirp L (s + d) =
      chirp L d * Complex.exp (-(2 * Real.pi * Complex.I * (s : ℂ) * d / L)) := by
  rw [chirp_add, ← mul_assoc, ← mul_assoc, Complex.conj_mul', norm_chirp]
  simp

/-- For even `L` the Gauss sum satisfies `conj Γ_L · Γ_L = L`: expanding the product and shifting
the inner summation by the outer index leaves, for each difference `d`, a sum of roots of unity,
which vanishes unless `d = 0`. -/
theorem conj_chirpSum_mul_chirpSum {L : ℕ} (hL : Even L) :
    (starRingEnd ℂ) (chirpSum L) * chirpSum L = L := by
  rcases Nat.eq_zero_or_pos L with h0 | hpos
  · subst h0
    simp [chirpSum]
  have key : ∀ s ∈ Finset.range L, (starRingEnd ℂ) (chirp L s) * chirpSum L =
      ∑ d ∈ Finset.range L,
        chirp L d * Complex.exp (-(2 * Real.pi * Complex.I * (s : ℂ) * d / L)) := by
    intro s _
    have h := GaussBinomial.sum_range_add_of_periodic (fun m : ℕ => chirp L (m : ℤ)) L
      (fun m => by simpa using chirp_add_self hL (m : ℤ)) s
    rw [chirpSum, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hds : ((d + s : ℕ) : ℤ) = (s : ℤ) + (d : ℤ) := by
      push_cast
      ring
    rw [hds]
    simpa using conj_chirp_mul_chirp_add L s d
  calc (starRingEnd ℂ) (chirpSum L) * chirpSum L
      = ∑ s ∈ Finset.range L, (starRingEnd ℂ) (chirp L s) * chirpSum L := by
        rw [chirpSum, map_sum, Finset.sum_mul]
    _ = ∑ s ∈ Finset.range L, ∑ d ∈ Finset.range L,
          chirp L d * Complex.exp (-(2 * Real.pi * Complex.I * (s : ℂ) * d / L)) :=
        Finset.sum_congr rfl key
    _ = ∑ d ∈ Finset.range L, chirp L d *
          ∑ s ∈ Finset.range L, Complex.exp (-(2 * Real.pi * Complex.I * (s : ℂ) * d / L)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ d ∈ Finset.range L, if d = 0 then (L : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        split_ifs with h
        · subst h
          simp [chirp_zero]
        · rw [sum_exp_neg_two_pi_mul_div (Nat.pos_of_ne_zero h) (Finset.mem_range.1 hd),
            mul_zero]
    _ = L := by
        rw [Finset.sum_ite_eq' (Finset.range L) 0 (fun _ => (L : ℂ))]
        simp [hpos]

/-- The modulus of the quadratic Gauss sum `∑_{t < L} exp (-π i t² / L)` of even length `L` is
`√L`. -/
theorem norm_chirpSum (L : ℕ) (hL : Even L) : ‖chirpSum L‖ = Real.sqrt L := by
  have h := conj_chirpSum_mul_chirpSum hL
  rw [Complex.conj_mul'] at h
  have h2 : ‖chirpSum L‖ ^ 2 = (L : ℝ) := by exact_mod_cast h
  rw [← h2, Real.sqrt_sq (norm_nonneg _)]

end GaussSum
