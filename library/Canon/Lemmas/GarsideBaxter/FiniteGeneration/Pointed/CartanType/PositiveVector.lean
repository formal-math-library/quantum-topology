/-
Generalised Cartan matrices with a positive vector whose image is positive.
-/
import Canon.RootSystem.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Generalised Cartan matrices with a positive vector

A generalised Cartan matrix that sends some positive vector to a positive one is symmetrisable,
its graph being a forest, and it is of finite type.

## Main results

* `GarsideBaxter.FiniteGeneration.Pointed.exists_symmetrizer`: the symmetrisers, with no prime
  factor above three when two opposite entries have product at most three.
* `GarsideBaxter.FiniteGeneration.Pointed.isFiniteType_of_positive`: finite type.
-/

open scoped BigOperators

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {ι : Type*} [Fintype ι]

/-- **Symmetrisers.** -/
theorem exists_symmetrizer [DecidableEq ι] {A : Matrix ι ι ℤ} (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 → A j i = 0)
    (hprod : ∀ i j, i ≠ j → A i j * A j i ≤ 3) {x : ι → ℚ} (hx : ∀ i, 0 < x i)
    (hAx : ∀ i, 0 < ∑ j, (A i j : ℚ) * x j) :
    ∃ d : ι → ℕ, (∀ i, 0 < d i ∧ ∀ p : ℕ, p.Prime → p ∣ d i → p ≤ 3) ∧
      ∀ i j, (d i : ℤ) * A i j = (d j : ℤ) * A j i := by
  suffices ∀ s : Finset ι, ∃ d : ι → ℕ, (∀ i, 0 < d i ∧ ∀ p : ℕ, p.Prime → p ∣ d i → p ≤ 3) ∧
      ∀ i ∈ s, ∀ j ∈ s, (d i : ℤ) * A i j = (d j : ℤ) * A j i by
    obtain ⟨d, hd, h⟩ := this Finset.univ
    exact ⟨d, hd, fun i j => h i (Finset.mem_univ i) j (Finset.mem_univ j)⟩
  intro s
  induction s using Finset.strongInduction with
  | _ s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨fun _ => 1,
      fun i => ⟨one_pos, fun (p : ℕ) (hp : p.Prime) h => absurd (Nat.dvd_one.1 h) hp.ne_one⟩,
      by simp⟩
  -- a column with at most one neighbour
  obtain ⟨a, ha, hcol⟩ : ∃ a ∈ s, ∑ i ∈ s.erase a, -A i a ≤ 1 := by
    by_contra hcon
    have h1 : ∀ i ∈ s, 0 < ∑ j ∈ s, (A i j : ℚ) * x j := fun i hi => by
      refine (hAx i).trans_le ?_
      rw [← Finset.sum_sdiff (Finset.subset_univ s), add_le_iff_nonpos_left]
      refine Finset.sum_nonpos fun j hj => mul_nonpos_of_nonpos_of_nonneg ?_ (hx j).le
      exact_mod_cast hoff i j fun e => (Finset.mem_sdiff.1 hj).2 (e ▸ hi)
    have h2 := Finset.sum_pos h1 hs
    rw [Finset.sum_comm] at h2
    refine h2.not_ge (Finset.sum_nonpos fun j hj => ?_)
    rw [← Finset.sum_mul, ← Finset.sum_erase_add _ _ hj, hdiag]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (hx j).le
    have h3 : (2 : ℤ) ≤ ∑ i ∈ s.erase j, -A i j := by
      by_contra h4
      exact hcon ⟨j, hj, by omega⟩
    rw [Finset.sum_neg_distrib] at h3
    have h4 : ((∑ i ∈ s.erase j, A i j : ℤ) : ℚ) ≤ -2 := by exact_mod_cast (by omega)
    push_cast at h4 ⊢
    linarith
  obtain ⟨d, hd, hsym⟩ := ih (s.erase a) (Finset.erase_ssubset ha)
  by_cases hb : ∀ i ∈ s.erase a, A i a = 0
  · refine ⟨Function.update d a 1, fun i => ?_, fun i hi j hj => ?_⟩
    · by_cases hia : i = a
      · subst hia
        simpa using fun (p : ℕ) (hp : p.Prime) h => absurd h hp.ne_one
      · simpa [hia] using hd i
    · by_cases hia : i = a <;> by_cases hja : j = a
      · rw [hia, hja]
      · have := hb j (Finset.mem_erase.2 ⟨hja, hj⟩)
        simp [hia, hja, this, hzero _ _ this]
      · have := hb i (Finset.mem_erase.2 ⟨hia, hi⟩)
        simp [hia, hja, this, hzero _ _ this]
      · simpa [hia, hja] using hsym i (Finset.mem_erase.2 ⟨hia, hi⟩) j
          (Finset.mem_erase.2 ⟨hja, hj⟩)
  obtain ⟨b, hb'⟩ := not_forall.1 hb
  obtain ⟨hbs, hba⟩ := Classical.not_imp.1 hb'
  have hne : b ≠ a := (Finset.mem_erase.1 hbs).1
  have hneg : ∀ i ∈ s.erase a, 0 ≤ -A i a := fun i hi => by
    have := hoff i a (Finset.mem_erase.1 hi).1
    omega
  have hb1 : A b a = -1 := by
    have h1 := Finset.single_le_sum hneg hbs
    have h2 := hoff b a hne
    omega
  have hrest : ∀ i ∈ s.erase a, i ≠ b → A i a = 0 := fun i hi hib => by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg
      (s := ({i, b} : Finset ι)) (t := s.erase a) (f := fun i => -A i a)
      (Finset.insert_subset hi (Finset.singleton_subset_iff.2 hbs)) (fun l hl _ => hneg l hl)
    rw [Finset.sum_pair hib] at h1
    have h2 := hneg i hi
    omega
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le
    (show 0 ≤ -A a b by have := hoff a b hne.symm; omega)
  have ht1 : 1 ≤ t ∧ t ≤ 3 := by
    have h1 : A a b ≠ 0 := fun h => hba (hzero _ _ h)
    have h2 := hprod a b hne.symm
    rw [hb1] at h2
    omega
  refine ⟨Function.update (fun i => t * d i) a (d b), fun i => ?_, fun i hi j hj => ?_⟩
  · by_cases hia : i = a
    · subst hia
      simpa using hd b
    · simp only [Function.update_of_ne hia]
      refine ⟨Nat.mul_pos (by omega) (hd i).1, fun p hp h => ?_⟩
      rcases hp.dvd_mul.1 h with h | h
      · exact (Nat.le_of_dvd (by omega) h).trans ht1.2
      · exact (hd i).2 p hp h
  · have key : ∀ j ∈ s, j ≠ a →
        ((d b : ℕ) : ℤ) * A a j = ((t * d j : ℕ) : ℤ) * A j a := fun j hj hja => by
      by_cases hjb : j = b
      · subst hjb
        rw [hb1, show A a j = -(t : ℤ) by omega]
        push_cast
        ring
      · have := hrest j (Finset.mem_erase.2 ⟨hja, hj⟩) hjb
        simp [this, hzero _ _ this]
    by_cases hia : i = a <;> by_cases hja : j = a
    · rw [hia, hja]
    · simpa [hia, hja] using key j hj hja
    · simpa [hia, hja] using (key i hi hia).symm
    · have := hsym i (Finset.mem_erase.2 ⟨hia, hi⟩) j (Finset.mem_erase.2 ⟨hja, hj⟩)
      simp only [Function.update_of_ne hia, Function.update_of_ne hja, Nat.cast_mul, mul_assoc]
      rw [this]

/-- **Finite type.** -/
theorem isFiniteType_of_positive (C : QuantumGroup.CartanDatum ι) {x : ι → ℚ}
    (hx : ∀ i, 0 < x i) (hAx : ∀ i, 0 < ∑ j, (C.cartan i j : ℚ) * x j) : C.IsFiniteType := by
  classical
  intro β hβ
  set S : ι → ι → ℚ := fun i j => (C.d i : ℚ) * C.cartan i j with hS
  have hsymm : ∀ i j, S i j = S j i := fun i j => by
    simp only [hS]
    exact_mod_cast C.symm i j
  set u : ι → ℚ := fun i => β i / x i with hu
  have hnorm : ((C.rootNorm β : ℤ) : ℚ) = ∑ i, ∑ j, x i * x j * S i j * (u i * u j) := by
    simp only [QuantumGroup.CartanDatum.rootNorm, QuantumGroup.CartanDatum.form,
      QuantumGroup.CartanDatum.toWeight, QuantumGroup.CartanDatum.simpleRoot, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hu, hS]
    have := (hx i).ne'
    have := (hx j).ne'
    push_cast
    field_simp
  have hrow : ∀ i, ∑ j, x i * x j * S i j * u i ^ 2 =
      (C.d i : ℚ) * (x i * u i ^ 2) * ∑ j, (C.cartan i j : ℚ) * x j := fun i => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [hS]; ring
  have hpos : 0 < ∑ i, ∑ j, x i * x j * S i j * u i ^ 2 := by
    simp_rw [hrow]
    refine Finset.sum_pos' (fun i _ => mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hx i).le (sq_nonneg _))) (hAx i).le) ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ
    refine ⟨i, Finset.mem_univ i, mul_pos (mul_pos (Nat.cast_pos.2 (C.d_pos i))
      (mul_pos (hx i) (sq_pos_of_ne_zero ?_))) (hAx i)⟩
    simpa [hu, (hx i).ne'] using hi
  have hdiff : 0 ≤ ∑ i, ∑ j, -(x i * x j * S i j) * (u i - u j) ^ 2 := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · refine mul_nonneg (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (hx i).le (hx j).le) ?_)) (sq_nonneg _)
      simp only [hS]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (by exact_mod_cast C.cartan_nonpos i j hij)
  have hexpand : ∑ i, ∑ j, -(x i * x j * S i j) * (u i - u j) ^ 2 =
      2 * ((C.rootNorm β : ℤ) : ℚ) - 2 * ∑ i, ∑ j, x i * x j * S i j * u i ^ 2 := by
    have hswap : ∑ i, ∑ j, x i * x j * S i j * u j ^ 2 =
        ∑ i, ∑ j, x i * x j * S i j * u i ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [hsymm]; ring
    have hterm : ∀ i j, -(x i * x j * S i j) * (u i - u j) ^ 2 =
        2 * (x i * x j * S i j * (u i * u j)) - x i * x j * S i j * u i ^ 2 -
          x i * x j * S i j * u j ^ 2 := fun i j => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hnorm, hswap]
    ring
  have : (0 : ℚ) < (C.rootNorm β : ℤ) := by linarith
  exact_mod_cast this

end GarsideBaxter.FiniteGeneration.Pointed
