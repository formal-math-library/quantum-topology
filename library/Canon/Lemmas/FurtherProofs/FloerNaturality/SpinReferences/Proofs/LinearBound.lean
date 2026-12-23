/-
A linear bound for solutions of finitely many inequalities in a group of integral vectors.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Pi
import Mathlib.GroupTheory.Finiteness
import Mathlib.Order.WellQuasiOrder
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring

/-!
# A linear bound

The solutions of finitely many linear inequalities in a group of integral vectors are a finitely
generated monoid.  So a coordinate that vanishes for solutions with `n = 0` is at most a constant
times the sum of the absolute values of the coordinates `n`.

## Main results

* `FurtherProofs.FloerNaturality.exists_forall_neg_le`: the bound.
-/

namespace FurtherProofs.FloerNaturality

variable {Z ι : Type*} [Finite Z] [Fintype ι] {G : AddSubgroup ((Z → ℤ) × (ι → ℤ) × ℤ)}

/-- **The bound.**  If in the group `G` the inequalities `m ≤ h z` have only solutions with `0 ≤ m`
when `n = 0`, then `-m` is bounded by a constant times the sum of the absolute values of `n`. -/
theorem exists_forall_neg_le (hG : ∀ h m, (h, 0, m) ∈ G → (∀ z, m ≤ h z) → 0 ≤ m) :
    ∃ C : ℕ, ∀ h n m, (h, n, m) ∈ G → (∀ z, m ≤ h z) → -m ≤ C * ∑ i, |n i| := by
  classical
  -- non-negative solutions
  let Φ : (Z → ℕ) × (ι → ℕ × ℕ) × ℕ →+ (Z → ℤ) × (ι → ℤ) × ℤ :=
    { toFun := fun v => (fun z => v.1 z - v.2.2, fun i => (v.2.1 i).1 - (v.2.1 i).2, -v.2.2)
      map_zero' := by ext <;> simp
      map_add' := fun v v' => by
        ext <;> simp <;> ring }
  obtain ⟨S, hS⟩ := AddSubmonoid.fg_of_subtractive (P := G.toAddSubmonoid.comap Φ)
    fun x hx y hxy => by
      have h := G.sub_mem (show Φ (x + y) ∈ G from hxy) (show Φ x ∈ G from hx)
      rwa [map_add, add_sub_cancel_left] at h
  let size : (Z → ℕ) × (ι → ℕ × ℕ) × ℕ → ℕ := fun v => ∑ i, ((v.2.1 i).1 + (v.2.1 i).2)
  let C : ℕ := ∑ v ∈ S, v.2.2
  have key : ∀ v ∈ G.toAddSubmonoid.comap Φ, v.2.2 ≤ C * size v := by
    intro v hv
    rw [← hS] at hv
    induction hv using AddSubmonoid.closure_induction with
    | mem v hv =>
      rcases Nat.eq_zero_or_pos (size v) with h0 | h0
      · have hz : ∀ i, v.2.1 i = 0 := fun i => by
          have := Finset.sum_eq_zero_iff.1 h0 i (Finset.mem_univ i)
          exact Prod.ext (by simp; omega) (by simp; omega)
        have hmem : Φ v ∈ G := by
          have : v ∈ AddSubmonoid.closure (S : Set _) := AddSubmonoid.subset_closure hv
          rwa [hS] at this
        have e : Φ v = (fun z => (v.1 z - v.2.2 : ℤ), 0, (-v.2.2 : ℤ)) :=
          Prod.ext rfl (Prod.ext (funext fun i => by simp [Φ, hz i]) rfl)
        have := hG _ _ (e ▸ hmem) fun z => by simp
        omega
      · exact (Finset.single_le_sum (f := fun v : (Z → ℕ) × (ι → ℕ × ℕ) × ℕ => v.2.2)
          (fun _ _ => Nat.zero_le _) hv).trans (Nat.le_mul_of_pos_right _ h0)
    | zero => simp
    | add v v' _ _ h h' =>
      have : size (v + v') = size v + size v' := by
        simp only [size, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp; ring
      rw [this, mul_add]
      exact add_le_add h h'
  refine ⟨C, fun h n m hm hle => ?_⟩
  rcases le_or_gt 0 m with h0 | h0
  · exact (neg_nonpos.2 h0).trans (by positivity)
  have := key (fun z => (h z - m).toNat, fun i => ((n i).toNat, (-n i).toNat), (-m).toNat) (by
    show Φ _ ∈ G
    convert hm using 1
    refine Prod.ext (funext fun z => ?_) (Prod.ext (funext fun i => ?_) ?_)
    · have := hle z
      simp [Φ]
      omega
    · simp [Φ]
      omega
    · simp [Φ]
      omega)
  have e : (size (fun z => (h z - m).toNat, fun i => ((n i).toNat, (-n i).toNat), (-m).toNat) : ℤ) =
      ∑ i, |n i| := by
    simp only [size, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total 0 (n i) with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  rw [← e]
  have h2 : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
  rw [← h2]
  exact_mod_cast this

end FurtherProofs.FloerNaturality
