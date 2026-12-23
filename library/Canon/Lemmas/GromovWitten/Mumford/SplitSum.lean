/-
Sums over the separating degenerations of a pointed curve as sums over decompositions.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphCut.Splits
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Multiset.Antidiagonal

/-!
# Sums over splits

A split of the type `(g, n)` shares out the genus and the marked points.  If the marked points carry
heights, a sum over the splits that sees only the genera and the heights on either side is a sum
over the ways to write the multiset of all heights as a sum of two.

## Main results

* `GromovWitten.sum_antidiagonal_map_val`: subsets and decompositions of a multiset.
* `GromovWitten.sum_split_eq`: the sum over splits.
-/

open Finset StableMappingClass.Recon

namespace GromovWitten

/-- Sharing out a set of points is decomposing the multiset of their heights. -/
theorem sum_antidiagonal_map_val {ι α A : Type*} [DecidableEq ι] [AddCommMonoid A] (K : ι → α)
    (f : Multiset α → Multiset α → A) (s : Finset ι) :
    ((s.val.map K).antidiagonal.map fun p => f p.1 p.2).sum =
      ∑ t ∈ s.powerset, f (t.val.map K) ((s \ t).val.map K) := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | insert a s ha ih =>
    have hval : ∀ t : Finset ι, a ∉ t → (insert a t).val.map K = K a ::ₘ t.val.map K :=
      fun t ht => by rw [insert_val_of_notMem ht, Multiset.map_cons]
    rw [sum_powerset_insert ha, hval s ha, Multiset.antidiagonal_cons, Multiset.map_add,
      Multiset.sum_add, Multiset.map_map, Multiset.map_map]
    refine congrArg₂ (· + ·) ((ih fun q r => f q (K a ::ₘ r)).trans ?_)
      ((ih fun q r => f (K a ::ₘ q) r).trans ?_)
    · refine sum_congr rfl fun t ht => ?_
      have hat : a ∉ t := fun h => ha (mem_powerset.1 ht h)
      rw [insert_sdiff_of_notMem s hat, hval _ fun h => ha (mem_sdiff.1 h).1]
    · refine sum_congr rfl fun t ht => ?_
      have hat : a ∉ t := fun h => ha (mem_powerset.1 ht h)
      rw [hval t hat, insert_sdiff_insert, sdiff_insert_of_notMem ha]

/-- **A sum over the splits** of a function of the genera and of the heights on the two sides, zero
on unstable sides. -/
theorem sum_split_eq {A : Type*} [AddCommMonoid A] {g n : ℕ} (K : Fin n → ℕ)
    (f : ℕ → ℕ → Multiset ℕ → Multiset ℕ → A)
    (hf : ∀ g₁ g₂ q r, ¬(2 < 2 * g₁ + (q.card + 1) ∧ 2 < 2 * g₂ + (r.card + 1)) →
      f g₁ g₂ q r = 0) :
    ∑ s : Split g n, f s.genusFst s.genusSnd (s.legs.val.map K) (s.legsᶜ.val.map K) =
      ∑ g' ∈ range (g + 1),
        ((univ.val.map K).antidiagonal.map fun p => f g' (g - g') p.1 p.2).sum := by
  simp only [sum_antidiagonal_map_val, powerset_univ, ← compl_eq_univ_sdiff]
  rw [← sum_product' (range (g + 1)) univ fun g' (t : Finset (Fin n)) =>
    f g' (g - g') (t.val.map K) (tᶜ.val.map K)]
  refine sum_of_injOn (fun s => (s.genusFst, s.legs)) (fun s _ t _ h => ?_) (fun s _ => ?_)
    (fun x hx hx' => ?_) fun s _ => ?_
  · have h1 := congrArg Prod.fst h
    have := s.genus_eq
    have := t.genus_eq
    exact Split.ext h1 (by dsimp only at h1; omega) (congrArg Prod.snd h)
  · have := s.genus_eq
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range, mem_univ, and_true]
    omega
  · refine hf _ _ _ _ fun h => hx' ?_
    rw [mem_product, mem_range] at hx
    simp only [Multiset.card_map, card_val] at h
    exact ⟨⟨x.1, g - x.1, x.2, by omega, h.1, h.2⟩, by simp, rfl⟩
  · dsimp only
    rw [show g - s.genusFst = s.genusSnd by have := s.genus_eq; omega]

end GromovWitten
