/-
The congruences of the functional of the power sum element, with the hooks filled in.
-/
import Canon.Lemmas.LMOV.Congruence.CycleCharacter
import Canon.Lemmas.LMOV.Congruence.Theta
import Canon.Lemmas.Young.HookLengthRow

/-!
# The functional of the power sum element at a root of unity

The hooks with their content sums and characters form a family as required by
`LMOV.Congruence.IsHookFamily`, and the values of central elements on them are congruent modulo
`[n]`; so the congruences of the functional `θ c = tr (c X)` hold for every element `X` of the
power sum.

## Main results

* `LMOV.Congruence.exists_isHookFamily`, `LMOV.Congruence.hasHookCongruence`.
* `LMOV.Congruence.IsPowerSumElt.sq_dvd_mul_sub`, `sq_dvd_twist_sub`, `sq_dvd_twist_inv_sub`,
  `exists_casimir_eq`, `pow_four_dvd_casimir_sub`: the congruences.
-/

noncomputable section

namespace LMOV.Congruence

open Finset HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

/-- Twice the content sum of the hook with `n` cells and leg `j`. -/
theorem two_mul_content_hook {n j : ℕ} {ν : YoungDiagram} (hν : ν.card = n)
    (hook : ν.hookLength (0, 0) = n) (hj : ν.colLen 0 = j + 1) :
    2 * ∑ c ∈ ν.cells, ((c.2 : ℤ) - c.1) = (n : ℤ) * ((n : ℤ) - 1 - 2 * j) := by
  have hrow := rowLen_of_hook hν hook hj
  rw [ν.sum_cells_eq_sum_rows hj.le fun c => (c.2 : ℤ) - c.1, sum_range_succ']
  obtain ⟨r, hr⟩ : ∃ r, n = r + 1 + j := ⟨n - j - 1, by
    have h1 : (0, 0) ∈ ν := mem_iff_lt_colLen.2 (by omega)
    rw [mem_iff_lt_rowLen, hrow 0, if_pos rfl] at h1
    omega⟩
  have h1 : ∀ i ∈ range j, ∑ b ∈ range (ν.rowLen (i + 1)),
      ((((i + 1, b) : ℕ × ℕ).2 : ℤ) - ((i + 1, b) : ℕ × ℕ).1) = -((i : ℤ) + 1) := fun i hi => by
    rw [mem_range] at hi
    rw [hrow, if_neg i.succ_ne_zero, if_pos (by omega), sum_range_one]
    simp
  have h2 : ∀ k : ℕ, 2 * ∑ i ∈ range k, ((i : ℤ) + 1) = (k : ℤ) * (k + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
  have h3 : ∀ k : ℕ, 2 * ∑ b ∈ range (k + 1), (b : ℤ) = (k : ℤ) * (k + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
  rw [sum_congr rfl h1, hrow 0, if_pos rfl, show n - j = r + 1 by omega, sum_neg_distrib]
  simp only [Nat.cast_zero, sub_zero]
  rw [hr]
  push_cast
  linear_combination h3 r - h2 j

/-- **The hooks form a hook family.** -/
theorem exists_isHookFamily (n : ℕ) : ∃ H : Fin n → YoungDiagram, IsHookFamily n H := by
  choose H h1 h2 h3 using fun j : Fin n => exists_hook j.isLt
  refine ⟨H, h1, h2, h3, fun j => two_mul_content_hook (h1 j) (h2 j) (h3 j), fun j => ?_,
    fun ν hν hne => ?_⟩
  · have h := rowLen_of_hook (h1 j) (h2 j) (h3 j) 1
    have hr : (H j).rowLen 1 ≤ 1 := by
      rw [h, if_neg one_ne_zero]
      split_ifs <;> omega
    rw [cycleCharacter_eq j.pos (h1 j), hookSign, if_pos hr, h3, Nat.add_sub_cancel, Int.cast_pow,
      Int.cast_neg, Int.cast_one]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [cycleCharacter]
    rw [cycleCharacter_eq hn hν, hookSign]
    by_cases hr : ν.rowLen 1 ≤ 1
    · exfalso
      have hc := card_add_one_of_hook hr (by omega)
      have hp := rowLen_zero_pos_and_colLen_zero_pos (ν := ν) (by omega)
      have hook : ν.hookLength (0, 0) = n := by
        simp only [YoungDiagram.hookLength]
        omega
      exact hne ⟨ν.colLen 0 - 1, by omega⟩ (eq_of_hook hn (h1 _) hν (h2 _) hook (by rw [h3]; rfl))
    · simp [hr]

variable {R : Type*} [CommRing R] [Algebra ℚ R] {s : Rˣ} {K : Type*} [Field K] [CharZero K]
  {f : R →+* K} {ht : Admissible (Units.map (f : R →* K) (s ^ 2))} [DecidableEq YoungDiagram]
  {m : ℕ} {ε : R} (hf : Function.Injective f) (hp : IsRootParam s (m + 1) ε)

include hf hp in
/-- **The values of central elements at the hooks agree modulo `[n]`.** -/
theorem hasHookCongruence {H : Fin (m + 1) → YoungDiagram} (hH : IsHookFamily (m + 1) H) :
    HasHookCongruence s f ht H := by
  intro c ω hc hω
  obtain ⟨w, hw, hcong⟩ := exists_hook_eigenvalues ht hf hp hc
  have key : ∀ j : Fin (m + 1), ω (H j) = w j := fun j => by
    obtain ⟨U, hU, -⟩ := exists_std_rowReading (H j) (hH.card j)
    obtain ⟨y, -, -, hy⟩ := exists_shapeElt s f ht (hH.card j)
    have hr : U.shape.rowLen 1 ≤ 1 := by
      rw [hU, rowLen_of_hook (hH.card j) (hH.hookLength_eq j) (hH.colLen_eq j) 1,
        if_neg one_ne_zero]
      split_ifs <;> omega
    have h := (hω (H j) (hH.card j) y).symm.trans (blockTrace_central_mul s f ht hc y hU)
    rw [hy, if_pos rfl, hw U hr, hU, hH.colLen_eq, Nat.add_sub_cancel] at h
    exact hf (mul_right_cancel₀ (map_hookScalar_ne_zero s f ht _) h)
  intro i j
  rw [key, key]
  exact hcong i j i.isLt j.isLt

namespace IsPowerSumElt

variable {X : Hk s (m + 1)} (hX : IsPowerSumElt s f ht (m + 1) X) {c d : Hk s (m + 1)}

include hf hp hX

omit [Algebra ℚ R] in
/-- `θ 1` is `(-z) ^ (n - 1)`. -/
theorem stdTrace_eq : stdTrace s (m + 1) X = (-skeinZ s) ^ m := by
  obtain ⟨H, hH⟩ := exists_isHookFamily (m + 1)
  rw [stdTrace_powerSumElt hf hp hX hH, ← sum_range fun j => hookWeight s (m + 1) j,
    hp.sum_hookWeight, Nat.add_sub_cancel]

/-- `θ 1 θ (c d) = θ c θ d` modulo `e ^ 2`. -/
theorem sq_dvd_mul_sub (hc : ∀ g, c * g = g * c) (hd : ∀ g, d * g = g * d) :
    skeinE s (m + 1) ^ 2 ∣ stdTrace s (m + 1) X * stdTrace s (m + 1) (c * d * X) -
      stdTrace s (m + 1) (c * X) * stdTrace s (m + 1) (d * X) := by
  obtain ⟨H, hH⟩ := exists_isHookFamily (m + 1)
  exact sq_dvd_stdTrace_mul_sub hf hp hX hH (hasHookCongruence hf hp hH) hc hd

/-- The full twist is `ε ^ (n - 1)` under `θ`, modulo `e ^ 2`. -/
theorem sq_dvd_twist_sub (hc : ∀ g, c * g = g * c) :
    skeinE s (m + 1) ^ 2 ∣
      stdTrace s (m + 1) ((bundleTwist s (m + 1) : Hk s (m + 1)) * c * X) -
        ε ^ m * stdTrace s (m + 1) (c * X) := by
  obtain ⟨H, hH⟩ := exists_isHookFamily (m + 1)
  exact sq_dvd_stdTrace_bundleTwist_mul_sub hf hp hX hH (hasHookCongruence hf hp hH) hc

/-- The inverse full twist is `ε ^ (n - 1)` under `θ`, modulo `e ^ 2`. -/
theorem sq_dvd_twist_inv_sub (hc : ∀ g, c * g = g * c) :
    skeinE s (m + 1) ^ 2 ∣
      stdTrace s (m + 1)
          ((((bundleTwist s (m + 1))⁻¹ : (Hk s (m + 1))ˣ) : Hk s (m + 1)) * c * X) -
        ε ^ m * stdTrace s (m + 1) (c * X) := by
  obtain ⟨H, hH⟩ := exists_isHookFamily (m + 1)
  exact sq_dvd_stdTrace_bundleTwist_inv_mul_sub hf hp hX hH (hasHookCongruence hf hp hH) hc

omit [Algebra ℚ R] in
/-- The Casimir sum of the power sum element is divisible by `e ^ 2`. -/
theorem exists_casimir_eq : ∃ Y, casimir s X = skeinE s (m + 1) ^ 2 • Y :=
  exists_casimir_eq_sq_smul hf hp hX fun g =>
    bundleNum_dvd_cycleCharacter_trace ht (Nat.succ_pos m) g

/-- The congruence modulo `e ^ 4`. -/
theorem pow_four_dvd_casimir_sub (hc : ∀ g, c * g = g * c) :
    skeinE s (m + 1) ^ 4 ∣ -(-skeinZ s) ^ (m + 1) * skeinZ s ^ 2 *
        stdTrace s (m + 1) (c * (((bundleTwist s (m + 1))⁻¹ : (Hk s (m + 1))ˣ) : Hk s (m + 1)) *
          casimir s X * X) -
      ε ^ m * ((m + 1 : ℕ) : R) * skeinZ s * skeinE s (m + 1) ^ 2 *
        stdTrace s (m + 1) (c * X) := by
  obtain ⟨H, hH⟩ := exists_isHookFamily (m + 1)
  exact pow_four_dvd_stdTrace_casimir_sub hf hp hX hH (hasHookCongruence hf hp hH) hc

end IsPowerSumElt

end LMOV.Congruence
