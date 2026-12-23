/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat

/-!
# Sums over states of arcs

An arc has a state in its middle, and a half of an arc has one at its end.  The sums here run over
all of them.

## Main results

* `FurtherTheory.GraphHQFT.exists_finsum_eq_sum`: such a sum, as a function of one factor.
* `FurtherTheory.GraphHQFT.finsum_option_sum`: sums for one more arc and two more ends.
-/

open Function

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k A A' H H' : Type*} [Field k]

/-- Functions of families of numbers that vanish for large numbers. -/
theorem hasFiniteSupport_of_bound [Finite A] [Finite H] {f : (A → ℕ) × (H → ℕ) → k} (N : ℕ)
    (hf : ∀ x, (∃ a, N ≤ x.1 a) ∨ (∃ h, N ≤ x.2 h) → f x = 0) : f.HasFiniteSupport := by
  refine ((Set.Finite.pi' fun _ : A => Set.finite_Iio N).prod
    (Set.Finite.pi' fun _ : H => Set.finite_Iio N)).subset fun x hx => ⟨fun a => ?_, fun h => ?_⟩
  · exact not_le.1 fun ha => hx (hf x (.inl ⟨a, ha⟩))
  · exact not_le.1 fun ha => hx (hf x (.inr ⟨h, ha⟩))

/-- **Sums over states of arcs in their middles and at their ends**, where the factor of one end is
left open. -/
theorem exists_finsum_eq_sum [Finite A] [Fintype H] [DecidableEq H] (r : H → A) (h₂ : H)
    (hr : ∀ a, ∃ h ≠ h₂, r h = a) {T : H → ℕ → ℕ → k}
    (hT : ∀ h, ∃ N, ∀ p q, N ≤ p ∨ N ≤ q → T h p q = 0) (K : (H → ℕ) → k) (N₂ : ℕ) :
    ∃ (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → k), ∀ t : ℕ → ℕ → k, (∀ p q, N₂ ≤ q → t p q = 0) →
      ∑ᶠ (m : A → ℕ) (n : H → ℕ), (∏ h ∈ Finset.univ.erase h₂, T h (m (r h)) (n h)) * K n *
        t (m (r h₂)) (n h₂) = ∑ x ∈ S, c x * t x.1 x.2 := by
  classical
  have := Fintype.ofFinite A
  choose N hN using hT
  obtain ⟨B, hB₂, hB⟩ : ∃ B, N₂ ≤ B ∧ ∀ h, N h ≤ B :=
    ⟨max N₂ (Finset.univ.sup N), le_max_left _ _,
      fun h => (Finset.le_sup (Finset.mem_univ h)).trans (le_max_right _ _)⟩
  let P : Finset ((A → ℕ) × (H → ℕ)) :=
    (Fintype.piFinset fun _ => Finset.range B) ×ˢ Fintype.piFinset fun _ => Finset.range B
  let g (x : (A → ℕ) × (H → ℕ)) : ℕ × ℕ := (x.1 (r h₂), x.2 h₂)
  refine ⟨P.image g, fun z => ∑ x ∈ P with g x = z,
    (∏ h ∈ Finset.univ.erase h₂, T h (x.1 (r h)) (x.2 h)) * K x.2, fun t ht => ?_⟩
  let F (x : (A → ℕ) × (H → ℕ)) : k :=
    (∏ h ∈ Finset.univ.erase h₂, T h (x.1 (r h)) (x.2 h)) * K x.2 * t (x.1 (r h₂)) (x.2 h₂)
  have h₀ : ∀ x h, h ≠ h₂ → B ≤ x.1 (r h) ∨ B ≤ x.2 h → F x = 0 := fun x h hh hx => by
    have h₁ : (∏ h ∈ Finset.univ.erase h₂, T h (x.1 (r h)) (x.2 h)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hh, Finset.mem_univ h⟩)
        (hN h _ _ (hx.imp (hB h).trans (hB h).trans))
    rw [show F x = _ * _ * _ from rfl, h₁, zero_mul, zero_mul]
  have hF : ∀ x, (∃ a, B ≤ x.1 a) ∨ (∃ h, B ≤ x.2 h) → F x = 0 := by
    rintro x (⟨a, ha⟩ | ⟨h, hh⟩)
    · obtain ⟨h, hh, rfl⟩ := hr a
      exact h₀ x h hh (.inl ha)
    · by_cases h' : h = h₂
      · subst h'
        exact mul_eq_zero_of_right _ (ht _ _ (hB₂.trans hh))
      · exact h₀ x h h' (.inr hh)
  rw [← finsum_curry F (hasFiniteSupport_of_bound B hF),
    finsum_eq_sum_of_support_subset (s := P) F fun x hx => ?_,
    ← Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem g hx)]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← (Finset.mem_filter.1 hx).2]
  · simp only [P, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Fintype.mem_piFinset,
      Finset.mem_range]
    exact ⟨fun a => not_le.1 fun h => hx (hF x (.inl ⟨a, h⟩)),
      fun h => not_le.1 fun h' => hx (hF x (.inr ⟨h, h'⟩))⟩

/-- **Sums over more states**: one more arc and two more ends. -/
theorem finsum_option_sum [Finite A'] [Finite H'] (a : Option A ≃ A') (b : H ⊕ Bool ≃ H')
    {f : (A' → ℕ) → (H' → ℕ) → k} (N : ℕ)
    (hf : ∀ m n, (∃ a, N ≤ m a) ∨ (∃ h, N ≤ n h) → f m n = 0)
    {g : (A → ℕ) → (H → ℕ) → ℕ → ℕ → ℕ → k}
    (hg : ∀ m n, f m n = g (fun r => m (a (some r))) (fun h => n (b (.inl h))) (m (a none))
      (n (b (.inr true))) (n (b (.inr false)))) :
    ∑ᶠ (m : A' → ℕ) (n : H' → ℕ), f m n =
      ∑ᶠ (m : A → ℕ) (n : H → ℕ) (m₂ : ℕ) (n₁ : ℕ) (n₂ : ℕ), g m n m₂ n₁ n₂ := by
  let E : (A' → ℕ) × (H' → ℕ) ≃ (A → ℕ) × (H → ℕ) × ℕ × ℕ × ℕ :=
    { toFun := fun x => (fun r => x.1 (a (some r)), fun h => x.2 (b (.inl h)), x.1 (a none),
        x.2 (b (.inr true)), x.2 (b (.inr false)))
      invFun := fun y => (fun r => (a.symm r).elim y.2.2.1 y.1,
        fun h => (b.symm h).elim y.2.1 fun e => bif e then y.2.2.2.1 else y.2.2.2.2)
      left_inv := by
        rintro ⟨m, n⟩
        refine Prod.ext (funext fun r => ?_) (funext fun h => ?_)
        · obtain ⟨_ | r, rfl⟩ := a.surjective r <;> simp
        · obtain ⟨h | _ | _, rfl⟩ := b.surjective h <;> simp
      right_inv := by
        rintro ⟨m, n, m₂, n₁, n₂⟩
        simp }
  let G (y : (A → ℕ) × (H → ℕ) × ℕ × ℕ × ℕ) : k := g y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2
  have hs : (fun x : (A' → ℕ) × (H' → ℕ) => f x.1 x.2).HasFiniteSupport :=
    hasFiniteSupport_of_bound N fun x => hf x.1 x.2
  have hE : (fun x : (A' → ℕ) × (H' → ℕ) => f x.1 x.2) = G ∘ E := funext fun x => hg x.1 x.2
  have hG : G.HasFiniteSupport := by
    rw [hE] at hs
    have : G = (G ∘ E) ∘ E.symm := funext fun y => by simp
    rw [this]
    exact hs.comp_of_injective E.symm.injective
  rw [← finsum_curry (fun x : (A' → ℕ) × (H' → ℕ) => f x.1 x.2) hs, hE]
  refine (finsum_comp_equiv E).trans ?_
  rw [finsum_curry G hG]
  refine finsum_congr fun m => ?_
  have h₁ : (fun y => G (m, y)).HasFiniteSupport := hG.comp_of_injective (Prod.mk_right_injective m)
  rw [finsum_curry (fun y => G (m, y)) h₁]
  refine finsum_congr fun n => ?_
  have h₂ : (fun y => G (m, n, y)).HasFiniteSupport :=
    h₁.comp_of_injective (Prod.mk_right_injective n)
  exact finsum_curry₃ (fun y => G (m, n, y)) h₂

end FurtherTheory.GraphHQFT

end
