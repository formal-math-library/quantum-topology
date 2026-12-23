/-
Lowest exponents of products of tetrahedron indices over a lattice.
-/
import Canon.Lemmas.KnotResurgence.TetrahedronIndex

/-!
# The lowest exponent of a summand of a lattice sum of tetrahedron indices

For integer data `A i t j` and `v i` the summand at `k` is
`(-t) ^ (c + v ⬝ k) ∏ J(ω t + (k A) t)`.  Its lowest exponent is known exactly, with a nonzero
coefficient (`summand_lead`).
-/

noncomputable section

open Finset HahnSeries

namespace ThreeDIndex.Convergence

variable {ι τ : Type*} [Fintype ι] [Fintype τ]

/-- The linear part of the three arguments at `t`: the combination of the rows of `A`. -/
def linearRow {K : Type*} [CommRing K] (A : ι → τ → Fin 3 → ℤ) (u : ι → K) (t : τ) (j : Fin 3) :
    K :=
  ∑ i, u i * (A i t j : K)

/-- The least of three numbers. -/
def least {K : Type*} [LinearOrder K] (y : Fin 3 → K) : K :=
  min (y 0) (min (y 1) (y 2))

/-- The sum of the products of the excesses over the least of three numbers, two at a time. -/
def excessProducts {K : Type*} [CommRing K] [LinearOrder K] (y : Fin 3 → K) : K :=
  (y 0 - least y) * (y 1 - least y) + (y 1 - least y) * (y 2 - least y) +
    (y 0 - least y) * (y 2 - least y)

/-- The arguments of the tetrahedron indices in the summand at `k`. -/
def argument (A : ι → τ → Fin 3 → ℤ) (ω : τ → Fin 3 → ℤ) (k : ι → ℤ) (t : τ) (j : Fin 3) : ℤ :=
  ω t j + linearRow A k t j

/-- The summand at `k`. -/
def summand (A : ι → τ → Fin 3 → ℤ) (v : ι → ℤ) (c : ℤ) (ω : τ → Fin 3 → ℤ) (k : ι → ℤ) :
    LaurentSeries ℤ :=
  negVarPow (c + ∑ i, v i * k i) * ∏ t,
    symmetricIndex (argument A ω k t 0) (argument A ω k t 1) (argument A ω k t 2)

/-- The lowest exponent of the summand at `k`. -/
def leadExponent (A : ι → τ → Fin 3 → ℤ) (v : ι → ℤ) (c : ℤ) (ω : τ → Fin 3 → ℤ) (k : ι → ℤ) : ℤ :=
  c + ∑ i, v i * k i + ∑ t, (excessProducts (argument A ω k t) - least (argument A ω k t))

/-- A lowest exponent of each factor gives one of a product, with the product of the signs. -/
theorem lead_prod {κ : Type*} (s : Finset κ) (f : κ → LaurentSeries ℤ) (e : κ → ℤ)
    (h0 : ∀ i ∈ s, ∀ d < e i, (f i).coeff d = 0) (h1 : ∀ i ∈ s, (f i).coeff (e i) ≠ 0) :
    (∀ d < ∑ i ∈ s, e i, (∏ i ∈ s, f i).coeff d = 0) ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, e i) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sum_empty]
    refine ⟨fun d hd => ?_, by simp⟩
    simp [hd.ne]
  | @insert a s ha ih =>
    obtain ⟨hs0, hs1⟩ := ih (fun i hi => h0 i (mem_insert_of_mem hi))
      fun i hi => h1 i (mem_insert_of_mem hi)
    have ha0 := h0 a (mem_insert_self a s)
    rw [prod_insert ha, sum_insert ha]
    refine ⟨fun d hd => coeff_mul_eq_zero ha0 hs0 hd, ?_⟩
    have := coeff_mul_add ha0 hs0 0
    simp only [Nat.cast_zero, add_zero, Nat.antidiagonal_zero, sum_singleton] at this
    rw [this]
    exact mul_ne_zero (h1 a (mem_insert_self a s)) hs1

variable (A : ι → τ → Fin 3 → ℤ) (v : ι → ℤ) (c : ℤ) (ω : τ → Fin 3 → ℤ) (k : ι → ℤ)

/-- The summand vanishes below its lowest exponent and not at it. -/
theorem summand_lead :
    (∀ d < leadExponent A v c ω k, (summand A v c ω k).coeff d = 0) ∧
      (summand A v c ω k).coeff (leadExponent A v c ω k) ≠ 0 := by
  obtain ⟨h0, h1⟩ := lead_prod univ
    (fun t => symmetricIndex (argument A ω k t 0) (argument A ω k t 1) (argument A ω k t 2))
    (fun t => excessProducts (argument A ω k t) - least (argument A ω k t))
    (fun t _ d hd => coeff_symmetricIndex_eq_zero (by simpa [lowestExponent, excessProducts, least]
      using hd))
    (fun t _ => by
      have := coeff_symmetricIndex_lowestExponent (argument A ω k t 0) (argument A ω k t 1)
        (argument A ω k t 2)
      simp only [lowestExponent, excessProducts, least] at this ⊢
      rw [this]
      exact Units.ne_zero _)
  simp only [summand, leadExponent, negVarPow, coeff_single_mul]
  refine ⟨fun d hd => by rw [h0 _ (by omega), mul_zero], ?_⟩
  rw [add_sub_cancel_left]
  exact mul_ne_zero (Units.ne_zero _) h1

end ThreeDIndex.Convergence

end
