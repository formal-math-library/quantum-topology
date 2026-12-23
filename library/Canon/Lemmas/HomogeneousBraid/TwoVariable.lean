/-
Series in `θ` and `ħ` and their values at `θ = n ħ`.
-/
import Canon.Lemmas.MelvinMorton.IntegralExpansion
import Canon.RingTheory.PowerSeries.ExpExpansion
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Series in `θ` and `ħ`

A series in two variables is a power series in `ħ` whose coefficients are power series in `θ`.
The large colour expansion of a family indexed by colours `n` is such a series, and the family
is given back by `θ = n ħ`.

* `HomogeneousBraid.diagonal`: the sum `∑ ħ ^ j W j (ħ)`.
* `HomogeneousBraid.evalColour`: the value at `θ = n ħ`.
* `HomogeneousBraid.shiftColour`: the translate `θ ↦ θ + k ħ`.
* `HomogeneousBraid.qPower`: the series `e ^ (d ħ)`.
* `HomogeneousBraid.eq_zero_of_forall_evalColour`: a series that vanishes at large colours is
  zero.

Lemma-level file: no notion of the library is defined here.
-/

namespace HomogeneousBraid

open PowerSeries Finset

/-- The sum `∑ j, ħ ^ j * W j (ħ)` of a series in two variables. -/
noncomputable def diagonal : PowerSeries (PowerSeries ℚ) →+* PowerSeries ℚ where
  toFun W := PowerSeries.mk fun k =>
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, coeff p.2 (coeff p.1 W)
  map_one' := by
    ext k
    rw [coeff_mk, Finset.sum_eq_single (0, k)]
    · simp
    · rintro ⟨i, j⟩ h hne
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at h
      have hi : i ≠ 0 := by
        rintro rfl
        exact hne (by simp_all)
      simp [coeff_one, hi]
    · simp
  map_mul' F G := by
    ext k
    rw [coeff_mk, MelvinMorton.sum_antidiagonal_coeff_coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [coeff_mk, coeff_mk]
  map_zero' := by
    ext k
    simp
  map_add' F G := by
    ext k
    simp [Finset.sum_add_distrib]

/-- The value at `θ = n ħ` of a series in `θ` and `ħ`. -/
noncomputable def evalColour (n : ℚ) : PowerSeries (PowerSeries ℚ) →+* PowerSeries ℚ :=
  diagonal.comp (PowerSeries.map (rescale n))

/-- The coefficients of the value at `θ = n ħ`. -/
theorem coeff_evalColour (n : ℚ) (W : PowerSeries (PowerSeries ℚ)) (k : ℕ) :
    coeff k (evalColour n W) =
      ∑ j ∈ range (k + 1), n ^ (k - j) * coeff (k - j) (coeff j W) := by
  simp only [evalColour, diagonal, RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, coeff_mk, PowerSeries.coeff_map, coeff_rescale]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => n ^ b * coeff b (coeff a W)) k

/-- The value at `θ = n ħ` of a series in `θ` alone. -/
theorem evalColour_C (n : ℚ) (f : PowerSeries ℚ) : evalColour n (C f) = rescale n f := by
  ext k
  rw [coeff_evalColour, Finset.sum_eq_single 0]
  · simp [coeff_rescale]
  · intro j _ hj
    simp [coeff_C, hj]
  · simp

/-- The series `e ^ (d ħ)`. -/
noncomputable def qPower (d : ℚ) : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.map C ((expUnitB d : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)

/-- The value of a series in `ħ` alone. -/
theorem evalColour_qPower (n d : ℚ) :
    evalColour n (qPower d) = ((expUnitB d : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
  ext k
  rw [coeff_evalColour, Finset.sum_eq_single k]
  · simp [qPower]
  · intro j hj hjk
    rw [mem_range] at hj
    simp [qPower, coeff_C, show k - j ≠ 0 by omega]
  · simp

/-- A series in two variables that vanishes at all large colours is zero. -/
theorem eq_zero_of_forall_evalColour (W : PowerSeries (PowerSeries ℚ)) {N₀ : ℕ}
    (h : ∀ n : ℕ, N₀ ≤ n → evalColour n W = 0) : W = 0 := by
  ext j p
  rw [map_zero, map_zero]
  set k := j + p with hk
  set P : Polynomial ℚ :=
    ∑ i ∈ range (k + 1), Polynomial.C (coeff (k - i) (coeff i W)) * Polynomial.X ^ (k - i) with hP
  have hP0 : P = 0 := by
    refine P.eq_zero_of_infinite_isRoot (Set.Infinite.mono ?_
      (Set.infinite_range_of_injective (f := fun n : ℕ => ((n + N₀ : ℕ) : ℚ)) fun a b hab => by
        simpa using hab))
    rintro _ ⟨n, rfl⟩
    have h1 := congrArg (coeff k) (h (n + N₀) (by omega))
    rw [coeff_evalColour, map_zero] at h1
    change P.eval (((n + N₀ : ℕ) : ℚ)) = 0
    rw [hP, Polynomial.eval_finsetSum, ← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have h2 := congrArg (fun Q => Polynomial.coeff Q p) hP0
  simp only [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at h2
  rw [Finset.sum_eq_single j] at h2
  · simpa [show k - j = p by omega] using h2
  · intro i hi hij
    rw [mem_range] at hi
    rw [if_neg (by omega)]
  · intro hj
    simp at hj
    omega

/-- The translate `θ ↦ θ + k ħ` of a series in `θ` and `ħ`, by Taylor's formula. -/
noncomputable def shiftColour (k : ℚ) (W : PowerSeries (PowerSeries ℚ)) :
    PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun j => ∑ p ∈ range (j + 1),
    C (k ^ p / p.factorial) * (derivative ℚ)^[p] (coeff (j - p) W)

/-- The coefficients of an iterated derivative. -/
theorem coeff_derivative_iterate (f : PowerSeries ℚ) (p q : ℕ) :
    coeff q ((derivative ℚ)^[p] f) = ((q + p).descFactorial p : ℚ) * coeff (q + p) f := by
  induction p generalizing q with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ_apply', coeff_derivative, ih,
      show q + 1 + p = q + (p + 1) by omega, Nat.descFactorial_succ,
      show q + (p + 1) - p = q + 1 by omega]
    push_cast
    ring

/-- The translate takes at `θ = n ħ` the value at `θ = (n + k) ħ`. -/
theorem evalColour_shiftColour (n k : ℚ) (W : PowerSeries (PowerSeries ℚ)) :
    evalColour n (shiftColour k W) = evalColour (n + k) W := by
  ext m
  rw [coeff_evalColour, coeff_evalColour]
  have hterm : ∀ j ∈ range (m + 1),
      n ^ (m - j) * coeff (m - j) (coeff j (shiftColour k W)) =
        ∑ p ∈ range (j + 1), n ^ (m - j) * k ^ p * ((m - (j - p)).choose p : ℚ) *
          coeff (m - (j - p)) (coeff (j - p) W) := by
    intro j hj
    rw [mem_range] at hj
    simp only [shiftColour, coeff_mk, map_sum, Finset.mul_sum, coeff_C_mul,
      coeff_derivative_iterate]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [mem_range] at hp
    rw [show m - j + p = m - (j - p) by omega, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
    have hp0 : (p.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
    field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_sigma' _ (fun j => range (j + 1))]
  have hbin : ∀ s ∈ range (m + 1), (n + k) ^ (m - s) * coeff (m - s) (coeff s W) =
      ∑ p ∈ range (m - s + 1), n ^ (m - s - p) * k ^ p * ((m - s).choose p : ℚ) *
        coeff (m - s) (coeff s W) := by
    intro s _
    rw [add_comm, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [Finset.sum_congr rfl hbin, Finset.sum_sigma' _ (fun s => range (m - s + 1))]
  refine Finset.sum_nbij' (fun x => ⟨x.1 - x.2, x.2⟩) (fun y => ⟨y.1 + y.2, y.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, p⟩ h
    simp only [mem_sigma, mem_range] at h ⊢
    omega
  · rintro ⟨s, p⟩ h
    simp only [mem_sigma, mem_range] at h ⊢
    omega
  · rintro ⟨j, p⟩ h
    simp only [mem_sigma, mem_range] at h
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    omega
  · rintro ⟨s, p⟩ h
    simp
  · rintro ⟨j, p⟩ h
    simp only [mem_sigma, mem_range] at h
    rw [show m - (j - p) - p = m - j by omega]

end HomogeneousBraid
