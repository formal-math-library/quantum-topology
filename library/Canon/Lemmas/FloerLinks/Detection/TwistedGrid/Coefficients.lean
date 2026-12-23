/-
The coefficients of a curved matrix over polynomials as the maps of a degeneration.
-/
import Canon.Lemmas.FloerLinks.Detection.Degeneration.SeriesAcyclic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Coefficient maps of a curved matrix

Let a square matrix over `R[T]` square to the scalar `a`.  Its coefficient matrices act on row
vectors; at first order their square is the coefficient of `a`, and the map of series they define
squares into the ideal of any element dividing all coefficients of `a`.  If the matrix keeps a
height of the indices, the maps keep the filtration by height.

## Main declarations

* `FloerLinks.Detection.coeffMap`, `FloerLinks.Detection.coeffMap_coeffMap_add`,
  `FloerLinks.Detection.exists_seriesMap_coeffMap_sq`.
* `FloerLinks.Detection.heightFiltration`, with its basic properties.
-/

open Finset Matrix Polynomial

namespace FloerLinks.Detection

variable {R σ : Type*} [CommRing R] [Fintype σ]

/-- The map of row vectors by the coefficient `p` of a matrix over `R[T]`. -/
noncomputable def coeffMap (M : Matrix σ σ R[X]) (p : ℕ) : (σ → R) →ₗ[R] (σ → R) :=
  Matrix.vecMulLinear (M.map fun f => f.coeff p)

/-- The coefficient map at a vector. -/
theorem coeffMap_apply (M : Matrix σ σ R[X]) (p : ℕ) (x : σ → R) :
    coeffMap M p x = x ᵥ* M.map fun f => f.coeff p :=
  rfl

/-- A coefficient of a product of matrices. -/
theorem map_coeff_mul (M N : Matrix σ σ R[X]) (j : ℕ) :
    (M * N).map (fun f => f.coeff j) = ∑ pq ∈ antidiagonal j,
      M.map (fun f => f.coeff pq.1) * N.map fun f => f.coeff pq.2 := by
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.sum_apply, finsetSum_coeff, coeff_mul]
  exact Finset.sum_comm

variable [DecidableEq σ] {M : Matrix σ σ R[X]} {a : R[X]} (h : M * M = a • 1)

include h in
/-- The products of coefficient maps of one total order sum to the coefficient of the square. -/
theorem sum_coeffMap_coeffMap (j : ℕ) (x : σ → R) :
    ∑ pq ∈ antidiagonal j, coeffMap M pq.2 (coeffMap M pq.1 x) = a.coeff j • x := by
  simp only [coeffMap_apply, Matrix.vecMul_vecMul, ← Matrix.vecMul_sum, ← map_coeff_mul, h]
  have : ((a • (1 : Matrix σ σ R[X])).map fun f => f.coeff j) = a.coeff j • (1 : Matrix σ σ R) := by
    refine Matrix.ext fun i k => ?_
    by_cases hik : i = k <;> simp [hik]
  rw [this, Matrix.vecMul_smul, Matrix.vecMul_one]

include h in
/-- The constant coefficient squares to the constant coefficient of the square. -/
theorem coeffMap_zero_coeffMap_zero (x : σ → R) :
    coeffMap M 0 (coeffMap M 0 x) = a.coeff 0 • x := by
  simpa using sum_coeffMap_coeffMap h 0 x

include h in
/-- The square at first order. -/
theorem coeffMap_coeffMap_add (x : σ → R) :
    coeffMap M 0 (coeffMap M 1 x) + coeffMap M 1 (coeffMap M 0 x) = a.coeff 1 • x := by
  rw [← sum_coeffMap_coeffMap h 1 x, Finset.Nat.sum_antidiagonal_succ]
  simp [add_comm]

omit [DecidableEq σ] in
/-- A coefficient map past the degrees of the entries is zero. -/
theorem coeffMap_eq_zero {N : ℕ} (hN : ∀ i k, (M i k).natDegree < N) {p : ℕ} (hp : N ≤ p) :
    coeffMap M p = 0 := by
  refine LinearMap.ext fun x => ?_
  have h0 : (M.map fun f => f.coeff p) = 0 := Matrix.ext fun i k =>
    coeff_eq_zero_of_natDegree_lt ((hN i k).trans_le hp)
  simp [coeffMap_apply, h0]

include h in
/-- **The map of series squares into the ideal of a common divisor of the coefficients.** -/
theorem exists_seriesMap_coeffMap_sq {u : R} (hu : ∀ j, u ∣ a.coeff j) {N : ℕ}
    (hN : ∀ i k, (M i k).natDegree < N) (s : R) (x : ℤ → σ → R) (n : ℤ) :
    ∃ z, seriesMap (coeffMap M) s N (seriesMap (coeffMap M) s N x) n = u • z := by
  choose b hb using hu
  refine ⟨∑ j ∈ range (2 * N), (s ^ j * b j) • x (n + 2 - 2 * j), ?_⟩
  have hterm : seriesMap (coeffMap M) s N (seriesMap (coeffMap M) s N x) n =
      ∑ pq ∈ range N ×ˢ range N, s ^ (pq.1 + pq.2) •
        coeffMap M pq.2 (coeffMap M pq.1 (x (n + 2 - 2 * ((pq.1 + pq.2 : ℕ) : ℤ)))) := by
    rw [seriesMap_apply, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [seriesMap_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, smul_smul, ← pow_add, add_comm q p,
      show n + 1 - 2 * (q : ℤ) + 1 - 2 * p = n + 2 - 2 * ((p + q : ℕ) : ℤ) by push_cast; ring]
  have hfib : ∀ j, j ∈ range (2 * N) → ∑ pq ∈ range N ×ˢ range N with pq.1 + pq.2 = j,
      s ^ (pq.1 + pq.2) • coeffMap M pq.2
        (coeffMap M pq.1 (x (n + 2 - 2 * ((pq.1 + pq.2 : ℕ) : ℤ)))) =
      u • (s ^ j * b j) • x (n + 2 - 2 * j) := fun j _ => by
    rw [Finset.sum_congr rfl (g := fun pq => s ^ j •
        coeffMap M pq.2 (coeffMap M pq.1 (x (n + 2 - 2 * j)))) fun pq hpq => by
      rw [(Finset.mem_filter.1 hpq).2]]
    rw [← Finset.smul_sum, Finset.sum_subset (s₂ := antidiagonal j), sum_coeffMap_coeffMap h, hb,
      smul_smul, smul_smul]
    · congr 1
      ring
    · intro pq hpq
      exact mem_antidiagonal.2 (Finset.mem_filter.1 hpq).2
    · intro pq hpq hno
      have he := mem_antidiagonal.1 hpq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, he, and_true,
        not_and, not_lt] at hno
      rcases lt_or_ge pq.1 N with h1 | h1
      · simp [coeffMap_eq_zero hN (hno h1)]
      · simp [coeffMap_eq_zero hN h1]
  rw [hterm, Finset.smul_sum, ← Finset.sum_fiberwise_of_maps_to (t := range (2 * N))
    (g := fun pq : ℕ × ℕ => pq.1 + pq.2) (fun pq hpq => ?_)]
  · exact Finset.sum_congr rfl hfib
  · simp only [Finset.mem_product, Finset.mem_range] at hpq ⊢
    omega

section Height

variable (v : σ → ℤ)

/-- The vectors supported in heights at least `n`. -/
def heightFiltration (n : ℤ) : Submodule R (σ → R) where
  carrier := {x | ∀ i, v i < n → x i = 0}
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' _ _ := rfl
  smul_mem' r x hx i hi := by simp [hx i hi]

omit [Fintype σ] [DecidableEq σ] in
/-- Membership in a step of the filtration by height. -/
theorem mem_heightFiltration {n : ℤ} {x : σ → R} :
    x ∈ heightFiltration v n ↔ ∀ i, v i < n → x i = 0 :=
  Iff.rfl

omit [Fintype σ] [DecidableEq σ] in
/-- The filtration decreases. -/
theorem heightFiltration_antitone : Antitone (heightFiltration (R := R) v) :=
  fun _ _ hle _ hx i hi => hx i (hi.trans_le hle)

omit [DecidableEq σ] in
/-- A matrix that never lowers the height keeps the filtration. -/
theorem heightFiltration_le_comap (hv : ∀ i k, M i k ≠ 0 → v i ≤ v k) (p : ℕ) (n : ℤ) :
    heightFiltration v n ≤ (heightFiltration v n).comap (coeffMap M p) := fun x hx k hk => by
  show ∑ i, x i * (M.map fun f => f.coeff p) i k = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hM : M i k = 0
  · simp [hM]
  · simp [hx i ((hv i k hM).trans_lt hk)]

omit [Fintype σ] [DecidableEq σ] in
/-- Regular elements saturate the filtration. -/
theorem mem_heightFiltration_of_smul_mem {u : R} (hu : ∀ r, u * r = 0 → r = 0) {n : ℤ}
    {x : σ → R} (hx : u • x ∈ heightFiltration v n) : x ∈ heightFiltration v n :=
  fun i hi => hu _ (by simpa using hx i hi)

omit [DecidableEq σ] in
/-- The filtration is finite. -/
theorem exists_heightFiltration_eq_top_bot :
    ∃ lo hi, heightFiltration (R := R) v lo = ⊤ ∧ heightFiltration (R := R) v hi = ⊥ := by
  obtain ⟨lo, hlo⟩ := (univ.image v).bddBelow
  obtain ⟨hi, hhi⟩ := (univ.image v).bddAbove
  refine ⟨lo, hi + 1, eq_top_iff.2 fun x _ i hi' => ?_, eq_bot_iff.2 fun x hx => ?_⟩
  · exact absurd hi' (not_lt.2 (hlo (by simp)))
  · exact funext fun i => hx i (Int.lt_add_one_iff.2 (hhi (by simp)))

end Height

end FloerLinks.Detection
