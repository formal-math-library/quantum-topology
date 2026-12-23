import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The square of a Koszul differential written on subsets

For sequences `a`, `b` indexed by `Fin m`, the map `e_S ↦ ∑ ± (a_r or b_r) e_{S ∆ r}` squares to
the multiplication by `∑ a_r b_r`.
-/

open scoped symmDiff

namespace FoamCat

namespace Koszul

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Toggling `r` changes the sign `(-1)` to the number of elements below `s` exactly if `r < s`. -/
theorem neg_one_pow_card_filter_symmDiff (S : Finset (Fin m)) (r s : Fin m) :
    (-1 : R) ^ ((S ∆ {r}).filter (· < s)).card =
      (if r < s then -1 else 1) * (-1 : R) ^ (S.filter (· < s)).card := by
  by_cases hrs : r < s
  · rw [if_pos hrs]
    by_cases hr : r ∈ S
    · have h : (S ∆ {r}).filter (· < s) = (S.filter (· < s)).erase r := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton,
          Finset.mem_erase]
        grind
      rw [h, ← Finset.card_erase_add_one (s := S.filter (· < s))
        (Finset.mem_filter.mpr ⟨hr, hrs⟩), pow_succ]
      ring
    · have h : (S ∆ {r}).filter (· < s) = insert r (S.filter (· < s)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton,
          Finset.mem_insert]
        grind
      rw [h, Finset.card_insert_of_notMem (by simp [hr]), pow_succ]
      ring
  · rw [if_neg hrs, one_mul]
    congr 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton]
    grind

/-- The square of a Koszul differential is the multiplication by `∑ a_r b_r`. -/
theorem linearCombination_linearCombination (a b : Fin m → R) (x : Finset (Fin m) →₀ R) :
    let D : (Finset (Fin m) →₀ R) →ₗ[R] (Finset (Fin m) →₀ R) :=
      Finsupp.linearCombination R fun S => ∑ r, Finsupp.single (symmDiff S {r})
        ((-1) ^ (S.filter (· < r)).card * if r ∈ S then b r else a r)
    D (D x) = (∑ r, a r * b r) • x := by
  intro D
  have key : D ∘ₗ D = (∑ r, a r * b r) • LinearMap.id := by
    refine Finsupp.lhom_ext' fun S => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, D, Finsupp.linearCombination_single,
      one_smul, map_sum, LinearMap.smul_apply, LinearMap.id_apply, Finset.smul_sum,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [← Finset.sum_product' (f := fun r s => Finsupp.single ((S ∆ {r}) ∆ {s})
      ((-1 : R) ^ (S.filter (· < r)).card * (if r ∈ S then b r else a r) *
        ((-1) ^ ((S ∆ {r}).filter (· < s)).card * if s ∈ S ∆ {r} then b s else a s)))]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ ×ˢ Finset.univ)
      fun p : Fin m × Fin m => p.1 = p.2]
    have off : ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin m × Fin m => ¬p.1 = p.2),
        Finsupp.single ((S ∆ {p.1}) ∆ {p.2})
          ((-1 : R) ^ (S.filter (· < p.1)).card * (if p.1 ∈ S then b p.1 else a p.1) *
            ((-1) ^ ((S ∆ {p.1}).filter (· < p.2)).card *
              if p.2 ∈ S ∆ {p.1} then b p.2 else a p.2)) = 0 := by
      refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ (fun _ _ => by simp)
      · rintro ⟨r, s⟩ hp
        have hne : r ≠ s := (Finset.mem_filter.mp hp).2
        have hmem : (s ∈ S ∆ {r}) ↔ s ∈ S := by
          simp [Finset.mem_symmDiff, hne.symm]
        have hmem' : (r ∈ S ∆ {s}) ↔ r ∈ S := by
          simp [Finset.mem_symmDiff, hne]
        simp only [Prod.swap_prod_mk, neg_one_pow_card_filter_symmDiff, hmem, hmem',
          symmDiff_right_comm S {s} {r}]
        rcases lt_or_gt_of_ne hne with h | h <;>
        · simp only [h, h.not_gt, if_true, if_false, ← Finsupp.single_add]
          rw [← Finsupp.single_zero ((S ∆ {r}) ∆ {s})]
          congr 1
          ring
      · rintro ⟨r, s⟩ hp _ h
        exact (Finset.mem_filter.mp hp).2 (Prod.ext_iff.mp h).2
      · rintro ⟨r, s⟩ hp
        simpa [eq_comm] using (Finset.mem_filter.mp hp).2
    rw [off, add_zero]
    have diag : (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin m × Fin m => p.1 = p.2) =
        Finset.univ.map ⟨fun r => (r, r), fun r s h => (Prod.ext_iff.mp h).1⟩ := by
      ext ⟨r, s⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_map]
      exact ⟨fun h => ⟨r, by subst h; rfl⟩, fun ⟨t, ht⟩ => by cases ht; rfl⟩
    rw [diag, Finset.sum_map, Finsupp.single_finsetSum]
    refine Finset.sum_congr rfl fun r _ => ?_
    change Finsupp.single ((S ∆ {r}) ∆ {r})
      ((-1 : R) ^ (S.filter (· < r)).card * (if r ∈ S then b r else a r) *
        ((-1) ^ ((S ∆ {r}).filter (· < r)).card * if r ∈ S ∆ {r} then b r else a r)) = _
    rw [symmDiff_assoc, symmDiff_self, symmDiff_bot, neg_one_pow_card_filter_symmDiff]
    congr 1
    rw [if_neg (lt_irrefl r), one_mul, mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg,
      one_pow, one_mul]
    by_cases hr : r ∈ S <;> simp [hr, Finset.mem_symmDiff, mul_comm]
  exact LinearMap.congr_fun key x

end Koszul

end FoamCat
